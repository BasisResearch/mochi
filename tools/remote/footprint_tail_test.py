#!/usr/bin/env python3
"""C31-R-foot-tail: the footprint tables must not go stale behind landings.

Run with --mochi CLIENT --mochid SERVER (or MOCHI and MOCHID). Private loopback
daemon, temporary store.

`reuseFootprint` may keep stamped tables and treat every change landed since as
a delta the reads fold themselves. That is correct for a tail up to
`footDeltaMax` (4096) and ruinous long before it: measured on a copy of
production, a forked plan costs about 1.15 s for each change in the delta --
246.5 s with a 267-change delta against 18.1 s with none -- while writing the
tables again costs 5.8 s once, at boot. Production carried 267 changes of delta
for a week, across 17 boots, logging "kept the stamped base of 1836 change(s),
248 in the delta" while it grew to 267, because 267 is far below 4096.

So: after enough landings, a boot must write the tables again rather than keep
a long tail. This gate lands past the bound and checks the next boot does.
"""
import argparse
import json
import os
from pathlib import Path
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / "spec/.lake/build/bin"
KEPT = re.compile(r"footprint tables: kept the stamped base of (\d+) change\(s\), (\d+) in the delta")
AGAIN = re.compile(r"footprint tables: (\d+) changes past their base, over (\d+); writing them again")
# `footTailMax` in Mochid.lean. A gate that allowed more would have passed the
# production fault it exists for.
TAIL_MAX = 5
LANDINGS = TAIL_MAX + 3

FAILED = []


def case(name, thunk):
    try:
        thunk()
    except AssertionError as e:
        FAILED.append(name)
        print("FAIL: %s: %s" % (name, e))
    except Exception as e:
        FAILED.append(name)
        print("FAIL: %s: %s: %s" % (name, type(e).__name__, e))
    else:
        print("ok: %s" % name)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


class Fixture:
    def __init__(self, root, client, server):
        self.root, self.client, self.server = root, client, server
        self.env = dict(PATH=os.environ["PATH"], LC_ALL="C", NO_PROXY="*", no_proxy="*",
                        HOME=str(root), TMPDIR=str(root), CURL_HOME=str(root),
                        XDG_CONFIG_HOME=str(root), MOCHI_TOKEN=os.urandom(16).hex(),
                        MOCHI_TYPED_RESOLVE="0", MOCHI_DISK_FLOOR="0", MOCHI_TELEMETRY="0",
                        MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1", MOCHI_RESOLVE_RETRY="0",
                        LEAN_NUM_THREADS="2")
        (root / "token").write_text(self.env["MOCHI_TOKEN"])
        (root / ".curlrc").write_text('header = "Authorization: Bearer %s"\n'
                                      % self.env["MOCHI_TOKEN"])
        self.store, self.work, seed = (root / k for k in ("store", "work", "seed"))
        for p in (self.store, self.work, seed):
            p.mkdir()
        for i in range(12):
            (seed / ("f%d.txt" % i)).write_text("".join("line %d\n" % j for j in range(40)))
        for args in (["init"], ["snapshot", "--agent", "seed", str(seed)]):
            subprocess.run([client, *args], cwd=self.store, env=self.env, check=True,
                           capture_output=True, timeout=60)
        self.logs = []

    def start(self):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        self.url = "http://127.0.0.1:%d" % port
        log = self.root / ("daemon%d.log" % len(self.logs))
        self.logs.append(log)
        self.proc = subprocess.Popen(
            [self.server, "serve", "--hot", "--footprint", "--port", str(port), "--private",
             "--token-file", str(self.root / "token"), "--plan-pool", "2"],
            cwd=self.store, env=self.env, stdout=log.open("wb"), stderr=subprocess.STDOUT,
            start_new_session=True)
        deadline = time.monotonic() + 120
        while time.monotonic() < deadline:
            check(self.proc.poll() is None, "daemon exited during boot: " + log.read_text()[-500:])
            if ("ready on 127.0.0.1:%d" % port) in log.read_text(errors="replace"):
                return
            time.sleep(0.05)
        raise AssertionError("daemon never became ready")

    def stop(self):
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        self.proc.wait(timeout=10)

    def run(self, *args, codes=(0,), timeout=180):
        p = subprocess.run([self.client, *args, "--remote", self.url], cwd=self.work,
                           env=self.env, capture_output=True, text=True, timeout=timeout)
        check(p.returncode in codes, (args, p.returncode, (p.stdout + p.stderr)[-300:]))
        return p.stdout + p.stderr

    def boot_log(self, which):
        return self.logs[which].read_text(errors="replace")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", default=os.environ.get("MOCHI", str(BIN / "mochi")))
    ap.add_argument("--mochid", default=os.environ.get("MOCHID", str(BIN / "mochid")))
    a = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="foot-tail-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        fx.start()
        try:
            for i in range(LANDINGS):
                ws = "w%d" % i
                fx.run("workspace", "new", ws, "--base", "head")
                (fx.work / ("ws/%s/f0.txt" % ws)).write_text("landing %d\n" % i)
                fx.run("land", "--agent", "tail", "--intent", "landing %d" % i, ws, codes=(0, 3))
        finally:
            fx.stop()
        # the tables were stamped on the first boot; this one is behind by LANDINGS
        fx.start()
        try:
            fx.run("workspace", "new", "after", "--base", "head")
        finally:
            fx.stop()
        second = fx.boot_log(1)

        def rewrote():
            kept = KEPT.search(second)
            again = AGAIN.search(second)
            if kept:
                tail = int(kept.group(2))
                check(tail <= TAIL_MAX,
                      "the second boot kept a tail of %d changes (bound %d) instead of writing the "
                      "tables again; every forked plan on that boot folds the tail itself, about "
                      "1.15 s a change" % (tail, TAIL_MAX))
            else:
                check(again is not None,
                      "the second boot neither kept a stamped base nor wrote the tables again; "
                      "the footprint path did not run: %r" % second[-400:])
        case("a boot behind the landings writes the footprint tables again", rewrote)

        def named():
            again = AGAIN.search(second)
            if again:
                check(int(again.group(1)) > int(again.group(2)),
                      "the rewrite line does not name a tail past its bound: %r" % again.group(0))
        case("the daemon says how far behind the tables were", named)

    if FAILED:
        print("footprint_tail_test: %d case(s) failed: %s" % (len(FAILED), ", ".join(FAILED)))
        return 1
    print("footprint_tail_test: every case passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
