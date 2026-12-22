#!/usr/bin/env python3
"""Regression for a loaded refresh overtaken by a publishing land.

Run with --mochi CLIENT --mochid SERVER (or MOCHI and MOCHID). Uses only a
private loopback daemon and a temporary store under this workspace. The
retry must outlive the old 10 s writer replan limit and leave the writer free.
"""
import argparse
from contextlib import contextmanager
import ctypes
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
ATTEMPT = re.compile(r"hot-refresh attempt=(\d+) gen=(\d+)")
EDIT = "local edit survives both attempts\n"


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


def children(pid):
    """Only direct children. macOS libproc avoids spawning a poller per fork."""
    if sys.platform == "darwin":
        buf = (ctypes.c_int * 32)()
        n = ctypes.CDLL("/usr/lib/libproc.dylib").proc_listchildpids(
            pid, buf, ctypes.sizeof(buf))
        check(n >= 0, "proc_listchildpids failed")
        return {p for p in buf if p > 0}
    result = set()
    for path in Path(f"/proc/{pid}/task").glob("*/children"):
        try:
            result.update(map(int, path.read_text().split()))
        except FileNotFoundError:
            pass
    return result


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
        # The CLI's checked-merge GET uses curl directly without MOCHI_TOKEN.
        # Its CURL_HOME and this throwaway token belong to this fixture alone.
        (root / ".curlrc").write_text('header = "Authorization: Bearer ' +
                                      self.env["MOCHI_TOKEN"] + '"\n')
        self.store, self.work, seed = (root / k for k in ("store", "work", "seed"))
        for path in (self.store, self.work, seed):
            path.mkdir()
        (seed / "head.txt").write_text("original\n")
        (seed / "edit.txt").write_text("untouched\n")
        # Give the observer time to stop even a fast child after the marker.
        (seed / "rows.txt").write_text("".join(f"line {i}\n" for i in range(2048)))
        for args in (["init"], ["snapshot", "--agent", "seed", str(seed)]):
            subprocess.run([client, *args], cwd=self.store, env=self.env, check=True,
                           capture_output=True, timeout=10)

    def disk(self):
        return tuple((self.store / ".mochi" / k).read_bytes() for k in ("objects", "log"))

    def ws(self, name):
        return self.work / "ws" / name

    def base(self, name):
        return int((self.ws(name) / ".mochi/base").read_text())

    def log(self):
        return self.logfile.read_text(errors="replace")

    @contextmanager
    def serve(self, label, limit=30000):
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        self.url = f"http://127.0.0.1:{port}"
        self.logfile = self.root / (label + ".log")
        with self.logfile.open("wb") as log:
            self.proc = subprocess.Popen(
                [self.server, "serve", "--hot", "--no-mapped", "--port", str(port),
                 "--private", "--token-file", self.root / "token",
                 "--plan-pool", "2", "--land-hard-ms", str(limit)],
                cwd=self.store, env=self.env, stdout=log, stderr=subprocess.STDOUT,
                start_new_session=True)
        try:
            def ready():
                check(self.proc.poll() is None, "daemon exited during boot")
                return next((line for line in self.log().splitlines()
                             if f"ready on 127.0.0.1:{port}" in line), None)
            line = wait_for(ready, 8, "loaded daemon")
            check(all(s in line for s in ("PRIVATE", "hot paths on", "in children", "pool 2")), line)
            yield
            check(self.proc.poll() is None, "daemon died")
        except BaseException:
            print(self.log()[-2500:], file=sys.stderr)
            raise
        finally:
            # Also kill a stopped child if a competing operation failed.
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.proc.wait(timeout=3)

    @contextmanager
    def request(self, *args):
        p = subprocess.Popen([self.client, *args, "--remote", self.url], cwd=self.work,
                             env=self.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             start_new_session=True)
        try:
            yield p
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.communicate(timeout=2)

    def finish(self, p):
        out = p.communicate(timeout=6)[0]
        check(p.returncode == 0, (p.args[1:4], p.returncode, out[:400]))

    def run(self, *args):
        with self.request(*args) as p:
            self.finish(p)

    def checkout(self, name):
        self.run("workspace", "new", name, "--base", "head")
        check((self.ws(name) / "edit.txt").read_text() == "untouched\n", "local edit published")

    def stopped(self, pid):
        check(self.proc.poll() is None and pid in children(self.proc.pid)
              and os.getpgid(pid) == self.proc.pid, "lost private planning child")
        return "T" in subprocess.check_output(
            ["ps", "-o", "state=", "-p", str(pid)], timeout=2, text=True)

    def stop_attempt(self, pending, number, exclude):
        # No competing request is started until the child is confirmed stopped.
        def marker():
            check(pending.poll() is None, f"refresh exited before attempt {number}")
            return any(int(i) == number for i, _ in ATTEMPT.findall(self.log()))
        wait_for(marker, 6, f"attempt {number} marker")
        daemon = self.proc.pid
        new = wait_for(lambda: children(daemon) - exclude, 2, f"attempt {number} fork")
        check(len(new) == 1, "ambiguous planning children")
        pid = new.pop()
        check(os.getpgid(pid) == daemon, "child outside private daemon session")
        os.kill(pid, signal.SIGSTOP)
        wait_for(lambda: self.stopped(pid), 1, "SIGSTOP")
        return pid

    def resume(self, pid, pending):
        check(self.stopped(pid) and pending.poll() is None, "refresh already ended")
        os.kill(pid, signal.SIGCONT)

    def journal(self):
        attempts = [(int(i), int(g)) for i, g in ATTEMPT.findall(self.log())]
        check([i for i, _ in attempts] == [1, 2] and attempts[1][1] > attempts[0][1], attempts)
        rows = [dict(field.split("=", 1) for field in line.split() if "=" in field)
                for line in self.log().splitlines() if line.startswith("mochid: request id=")]
        for kind, durable in (("agent:land", "1"), ("agent:refresh", "0")):
            got = [(r.get("outcome"), r.get("durable")) for r in rows if r.get("kind") == kind]
            check(got == [("answered", durable)], (kind, got))
        return attempts


def exercise(f):
    with f.serve("initial"):
        f.checkout("dirty")
        f.checkout("publisher")
        original = f.base("dirty")
        (f.ws("dirty") / "edit.txt").write_text(EDIT)
        (f.ws("publisher") / "head.txt").write_text("published\n")
        prior = f.disk()
        old = children(f.proc.pid)
        with f.request("refresh", "dirty") as pending:
            first = f.stop_attempt(pending, 1, old)
            f.run("land", "--agent", "publisher", "--intent", "advance head", "publisher")
            committed = f.disk()
            check(committed != prior, "land did not publish")
            old = children(f.proc.pid)
            f.resume(first, pending)
            retry = f.stop_attempt(pending, 2, old)
            start = time.monotonic()
            f.checkout("peer")
            check(f.base("peer") == original + 1, "peer saw wrong generation")
            check((f.ws("peer") / "head.txt").read_text() == "published\n", "peer missed land")
            check(f.stopped(retry), "peer waited for the retry")
            time.sleep(max(0, start + 10.5 - time.monotonic()))
            f.resume(retry, pending)
            f.finish(pending)
        check(f.base("dirty") == f.base("peer"), "refresh did not advance base")
        check((f.ws("dirty") / "head.txt").read_text() == "published\n", "stale result")
        check((f.ws("dirty") / "edit.txt").read_text() == EDIT, "lost local edit")
        check(f.disk() == committed, "refresh added a durable write")
        wait_for(lambda: "kind=agent:refresh " in f.log(), 2, "refresh journal")
        attempts = f.journal()

    with f.serve("restart"):
        f.checkout("recovered")
        check(f.base("recovered") == original + 1, "unexpected change count after restart")
        check((f.ws("recovered") / "head.txt").read_text() == "published\n", "lost land")
        check(f.disk() == committed, "recovery added durable writes")
    print(f"ok: attempts {attempts}, peer checkout during 10.5s retry hold, "
          "edit preserved, one durable change after restart")


def refused(f, reason):
    """A second advance is terminal. A new request may reuse the same workspace."""
    expire = reason == "time"
    with f.serve(reason, 5500 if expire else 30000):
        f.checkout("dirty")
        f.checkout("publisher")
        original = f.base("dirty")
        (f.ws("dirty") / "edit.txt").write_text(EDIT)
        before = {p: p.read_bytes() for p in f.ws("dirty").rglob("*") if p.is_file()}
        def publish(label):
            (f.ws("publisher") / "head.txt").write_text(label)
            f.run("land", "--agent", "publisher", "--intent", label, "publisher")
        old = children(f.proc.pid)
        with f.request("refresh", "dirty") as pending:
            first = f.stop_attempt(pending, 1, old)
            start = time.monotonic()
            publish("intervening")
            committed = f.disk()
            if expire:
                time.sleep(max(0, start + 3.4 - time.monotonic()))
            old = children(f.proc.pid)
            f.resume(first, pending)
            retry = f.stop_attempt(pending, 2, old)
            if expire:
                retry_start = time.monotonic()
                budgets = [int(x) for x in re.findall(r"hot-refresh .*?budget_ms=(\d+)", f.log())]
                check(len(budgets) == 2 and 0 < budgets[1] <= budgets[0] - 3200, budgets)
            else:
                publish("second")
                committed = f.disk()
                f.resume(retry, pending)
            # The stopped child must time out on its original remaining budget.
            out = pending.communicate(timeout=4)[0].lower()
            check(pending.returncode == 1 and b"nothing" in out and b"written" in out, out[:400])
        check(before == {p: p.read_bytes() for p in f.ws("dirty").rglob("*") if p.is_file()},
              "refusal changed workspace")
        rows = wait_for(lambda: [s for s in f.log().splitlines()
                                if s.startswith("mochid: request id=") and "kind=agent:refresh " in s],
                        2, "refusal journal")
        check(len(rows) == 1 and "outcome=refused:" + reason in rows[0]
              and "durable=0" in rows[0], rows)
        check([int(i) for i, _ in ATTEMPT.findall(f.log())] == [1, 2], "retry count")
        check(f.disk() == committed, "refused plan wrote to the store")
        check(retry not in children(f.proc.pid), "retry child not reaped")
        if expire:
            elapsed = int(re.search(r"\bms=(\d+)", rows[0]).group(1))
            check(5400 <= elapsed <= 6500, rows[0])
            actual = round((time.monotonic() - retry_start) * 1000)
            check(budgets[1] - 250 <= actual <= budgets[1] + 1000, (actual, budgets))
        f.run("refresh", "dirty")
        check(f.base("dirty") == original + (1 if expire else 2), "wrong base after fresh request")
        check((f.ws("dirty") / "edit.txt").read_text() == EDIT, "lost local edit on retry")
        check((f.ws("dirty") / "head.txt").read_text() == ("intervening" if expire else "second"),
              "retry missed a published file")
        check(f.disk() == committed, "retry appended to store")
        def completions():
            return re.findall(r"request id=(\d+) kind=agent:refresh ", f.log())
        wait_for(lambda: len(completions()) >= 2, 2, "fresh request completion")
        ids = completions()
        markers = re.findall(r"hot-refresh attempt=(\d+) .*?request_id=(\d+)", f.log())
        check(len(set(ids)) == len(ids) == 2 and
              markers == [("1", ids[0]), ("2", ids[0]), ("1", ids[1])], (ids, markers))
    print(f"ok: refused:{reason}, original workspace preserved, new request advanced without write")



def compare_generation(f, old):
    """Hold a publishing land ahead of refresh, then stall the stale replan."""
    with f.serve("compete"):
        f.checkout("dirty")
        f.checkout("publisher")
        original = f.base("dirty")
        (f.ws("dirty") / "edit.txt").write_text(EDIT)
        (f.ws("publisher") / "head.txt").write_text("published\n")
        for n in range(22):
            (f.ws("publisher") / f"extra{n}.txt").write_text("line\n"*512)
        def hold(skip, label):
            daemon = f.proc.pid
            until = time.monotonic() + 5
            while not (active := children(daemon) - skip):
                check(time.monotonic() < until, label)
                time.sleep(.0001)
            check(len(active) == 1, "multiple children")
            pid = active.pop()
            check(os.getpgid(pid) == daemon, "wrong process group")
            os.kill(pid, signal.SIGSTOP)
            wait_for(lambda: f.stopped(pid), 1, label)
            return pid
        skip = children(f.proc.pid)
        with f.request("land", "--agent", "publisher", "--intent", "advance", "publisher") as land:
            pub = hold(skip, "publishing child")
            pos = len(f.log())
            with f.request("refresh","dirty") as pending:
                wait_for(lambda: "kind=agent:status " in f.log()[pos:] or "kind=status " in f.log()[pos:],
                         4, "status")
                first = hold(skip | {pub}, "initial refresh")
                f.resume(pub, land)
                f.finish(land)
                committed = f.disk()
                f.resume(first, pending)
                marker = "retry kind=agent:refresh" if old else "hot-refresh attempt=2"
                wait_for(lambda: marker in f.log()[pos:], 4, "replacement marker")
                retry = hold(skip | {first, pub}, "replacement")
                start = time.monotonic()
                with f.request("workspace","new","peer","--base","head") as peer:
                    if old:
                        reply = pending.communicate(timeout=13)[0]
                        check(pending.returncode == 1 and b"time cap" in reply and b"nothing" in reply,
                              (pending.returncode,reply[:300]))
                        check(f.base("dirty") == original, "unexpected stale advancement")
                        f.finish(peer)
                    else:
                        f.finish(peer)
                        check(f.stopped(retry), "writer blocked")
                    peer_ms = round(1000*(time.monotonic()-start))
                if not old:
                    time.sleep(max(0, start + 10.5 - time.monotonic()))
                    f.resume(retry,pending)
                    f.finish(pending)
                check(f.base("peer") == original + 1, "peer saw wrong generation")
                check(f.disk() == committed, "second durable write")
        check((f.ws("dirty")/"edit.txt").read_text() == EDIT, "lost local edit")
        rows = [line for line in f.log().splitlines() if "request id=" in line and
                ("kind=agent:refresh " in line or ("kind=agent:workspace-new " in line and "ws=peer" in line))]
        print("old" if old else "candidate", "peer_ms",peer_ms,"base",original,f.base("dirty"),
              "metrics", [re.findall(r"(?:outcome|queue_ms|replan_ms|plan_ms|durable)=[^ ]+",line) for line in rows],
              flush=True)
        if old:
            f.run("refresh", "dirty")
        check(f.base("dirty") == original + 1 and f.disk() == committed, "unsafe retry")
        check((f.ws("dirty")/"edit.txt").read_text() == EDIT, "lost edit on retry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mochi", "--client", type=Path, default=os.getenv("MOCHI", BIN / "mochi"))
    parser.add_argument("--mochid", "--server", type=Path, default=os.getenv("MOCHID", BIN / "mochid"))
    parser.add_argument("--compare-1997", type=Path, metavar="OLD_DAEMON",
                        help="also run the paired publishing-land race under the same 30s cap")
    args = parser.parse_args()
    if args.compare_1997:
        for old, server in [(True, args.compare_1997), (False, args.mochid)]:
            with tempfile.TemporaryDirectory(prefix=".hot-refresh-", dir=ROOT) as tmp:
                compare_generation(Fixture(Path(tmp), args.mochi.resolve(), server.resolve()), old)
    with tempfile.TemporaryDirectory(prefix=".hot-refresh-", dir=ROOT) as tmp:
        exercise(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve()))
    for reason in ("stale", "time"):
        with tempfile.TemporaryDirectory(prefix=".hot-refresh-", dir=ROOT) as tmp:
            refused(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve()), reason)


if __name__ == "__main__":
    main()
