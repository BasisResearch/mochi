#!/usr/bin/env python3
"""C31-R-wsnew-span: `workspace new` must name the whole time it spends.

Run with --mochi CLIENT --mochid SERVER (or MOCHI and MOCHID). Uses only a
private loopback daemon and a temporary store.

Production's request line for kind=agent:workspace-new carried queue_ms,
dispatch_ms and plan_ms and nothing else, leaving about 1.8 s of a 4.8 s
request (p95 8.2 s, max 18.3 s on 2026-12-23) under no phase at all, so there
was no way to tell the daemon's own post-plan work from the socket write of a
multi-megabyte reply. Every phase of the request must have a name, or the next
agent profiling this path starts where I did.

Cases report every failure and run every case, rather than aborting at the
first (C31-R-statements-across-runs).
"""
import argparse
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
# Phases the request line may carry. The sum must account for `ms`.
PHASES = ("queue_ms", "dispatch_ms", "plan_ms", "wait_ms", "replan_ms", "commit_ms",
          "acts_ms", "send_ms", "wal_ms", "actions_ms", "rows_ms", "publish_ms")
# The parts of a request no phase can cover: accepting the connection, reading
# and decoding the body, and the journal line itself. Over loopback with a small
# store that remainder is about 1 ms, so this is 50x headroom and still tight
# enough that dropping a phase from the line fails here.
SLACK_MS = 50

FAILED = []


def case(name, thunk):
    try:
        thunk()
    except AssertionError as e:
        FAILED.append(name)
        print("FAIL: %s: %s" % (name, e))
    except Exception as e:                      # a broken case is a failure, not a crash
        FAILED.append(name)
        print("FAIL: %s: %s: %s" % (name, type(e).__name__, e))
    else:
        print("ok: %s" % name)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def wait_for(probe, seconds, label):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        value = probe()
        if value:
            return value
        time.sleep(.002)
    raise AssertionError("timeout waiting for " + label)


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
        (root / ".curlrc").write_text('header = "Authorization: Bearer ' +
                                      self.env["MOCHI_TOKEN"] + '"\n')
        self.store, self.work, seed = (root / k for k in ("store", "work", "seed"))
        for path in (self.store, self.work, seed):
            path.mkdir()
        # Enough bytes that a reply worth sending is actually sent.
        (seed / "head.txt").write_text("original\n")
        for i in range(24):
            (seed / f"file{i}.txt").write_text("".join(f"line {j}\n" for j in range(512)))
        for args in (["init"], ["snapshot", "--agent", "seed", str(seed)]):
            subprocess.run([client, *args], cwd=self.store, env=self.env, check=True,
                           capture_output=True, timeout=30)

    def log(self):
        return self.logfile.read_text(errors="replace")

    def start(self):
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        self.url = f"http://127.0.0.1:{port}"
        self.logfile = self.root / "daemon.log"
        with self.logfile.open("wb") as log:
            # The same engine production runs: --hot --footprint.
            self.proc = subprocess.Popen(
                [self.server, "serve", "--hot", "--footprint", "--port", str(port),
                 "--private", "--token-file", self.root / "token", "--plan-pool", "2"],
                cwd=self.store, env=self.env, stdout=log, stderr=subprocess.STDOUT,
                start_new_session=True)
        wait_for(lambda: self.proc.poll() is None
                 and f"ready on 127.0.0.1:{port}" in self.log(), 30, "loaded daemon")

    def stop(self):
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        self.proc.wait(timeout=5)

    def run(self, *args, timeout=120):
        p = subprocess.run([self.client, *args, "--remote", self.url], cwd=self.work,
                           env=self.env, capture_output=True, text=True, timeout=timeout)
        check(p.returncode == 0, (args, p.returncode, (p.stdout + p.stderr)[-400:]))
        return p.stdout + p.stderr

    def requests(self, kind=None):
        rows = []
        for line in self.log().splitlines():
            if "mochid: request id=" not in line:
                continue
            row = dict(f.split("=", 1) for f in line.split() if "=" in f)
            if kind is None or row.get("kind") == kind:
                rows.append(row)
        return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", default=os.environ.get("MOCHI", str(BIN / "mochi")))
    ap.add_argument("--mochid", default=os.environ.get("MOCHID", str(BIN / "mochid")))
    a = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="wsnew-phase-") as tmp:
        fx = Fixture(Path(tmp), a.mochi, a.mochid)
        fx.start()
        try:
            fx.run("workspace", "new", "w1", "--base", "head")
            rows = fx.requests("agent:workspace-new")
        finally:
            fx.stop()

        def one():
            check(len(rows) == 1, "want one workspace-new request line, got %d" % len(rows))
            check(rows[0].get("outcome") == "answered", rows[0].get("outcome"))
        case("one answered workspace-new request", one)

        def named():
            check(rows, "no request line to read")
            r = rows[0]
            missing = [k for k in ("dispatch_ms", "plan_ms", "acts_ms", "send_ms", "reply_kb")
                       if k not in r]
            check(not missing, "request line has no %s: %r" % (", ".join(missing), r))
        case("the line names dispatch, plan, post-plan work and the socket write", named)

        def accounted():
            check(rows, "no request line to read")
            r = rows[0]
            total = int(r["ms"])
            named_ms = sum(int(r[k]) for k in PHASES if k in r)
            check(total - named_ms <= SLACK_MS,
                  "%d ms of %d ms under no phase (slack %d); phases %r"
                  % (total - named_ms, total, SLACK_MS,
                     {k: r[k] for k in PHASES if k in r}))
        case("the named phases account for the request's own ms", accounted)

        def sized():
            check(rows, "no request line to read")
            check(int(rows[0]["reply_kb"]) > 0, "a checkout reply of 0 KB: %r" % rows[0])
        case("the line reports the reply size", sized)

    if FAILED:
        print("wsnew_phase_test: %d case(s) failed: %s" % (len(FAILED), ", ".join(FAILED)))
        return 1
    print("wsnew_phase_test: every case passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
