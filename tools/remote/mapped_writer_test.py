#!/usr/bin/env python3
"""Exercise the mapped writer with real forked planners, on loopback only.

Run with --mochi CLIENT --mochid SERVER or set MOCHI and MOCHID.
Defaults to spec/.lake/build/bin. No external dependencies or existing store.
"""
import argparse
from contextlib import contextmanager
import ctypes
import http.client
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import time


BIN = Path(__file__).resolve().parents[2] / "spec/.lake/build/bin"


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


def files(root):
    return {str(p.relative_to(root)): p.read_bytes()
            for p in root.rglob("*") if p.is_file()}


class Fixture:
    def __init__(self, root, client, server):
        self.root, self.client, self.server = root, client, server
        self.env = dict(PATH=os.environ["PATH"], LC_ALL="C", NO_PROXY="*", no_proxy="*",
                        CURL_HOME=str(root), XDG_CONFIG_HOME=str(root))
        self.env.update(HOME=str(root), MOCHI_TYPED_RESOLVE="0", MOCHI_DISK_FLOOR="0",
                        MOCHI_TELEMETRY="0", MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1",
                        MOCHI_RESOLVE_RETRY="0", LEAN_NUM_THREADS="2")
        self.store, self.work, source = (root / k for k in ("store", "work", "seed"))
        for path in (self.store, self.work, source):
            path.mkdir()
        (source / "head.txt").write_text("first\n")
        # Leave enough child work to catch the fork even on a fast host.
        (source / "rows.txt").write_text("".join(f"line {i}\n" for i in range(24576)))
        for args in (["init"], ["snapshot", "--agent", "seed", str(source)]):
            subprocess.run([client, *args], cwd=self.store, env=self.env, check=True,
                           capture_output=True, timeout=15)
        self.logs = []

    def disk(self):
        return tuple((self.store / ".mochi" / k).read_bytes() for k in ("objects", "log"))

    def ws(self, name):
        return self.work / "ws" / name

    def log(self):
        return self.logs[-1].read_text(errors="replace")

    @contextmanager
    def serve(self, lands=2, cap_ms=10000, mapped=True):
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        self.url = f"http://127.0.0.1:{port}"
        self.logs.append(self.root / f"server-{len(self.logs)}.log")
        with self.logs[-1].open("wb") as log:
            self.proc = subprocess.Popen(
                [self.server, "serve", "--footprint" if mapped else "--no-mapped", "--hot", "--port", str(port),
                 "--plan-pool", "1", "--lands", str(lands), "--land-hard-ms", str(cap_ms)],
                cwd=self.store, env=self.env, stdout=log, stderr=subprocess.STDOUT,
                start_new_session=True)
        try:
            def ready():
                check(self.proc.poll() is None, "daemon exited during boot")
                return f"ready on 127.0.0.1:{port}" in self.log()
            wait_for(ready, 15, "daemon")
            check(("(footprint;" in self.log()) == mapped, "wrong serving mode")
            yield
            check(self.proc.poll() is None, "daemon died")
        except BaseException:
            print(self.log()[-3000:], file=sys.stderr)
            raise
        finally:
            # The session includes only this test's daemon and its forked children.
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            self.proc.wait(timeout=4)

    def start(self, *args):
        return subprocess.Popen([self.client, *args, "--remote", self.url], cwd=self.work,
                                env=self.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def finish(self, p, failure=None, timeout=5):
        try:
            out = p.communicate(timeout=timeout)[0].decode(errors="replace")
        except subprocess.TimeoutExpired:
            p.kill()
            p.communicate(timeout=3)
            raise
        check((p.returncode == 0 if not failure else
               p.returncode > 0 and failure.lower() in out.lower()),
              f"{p.args[1:4]} returned {p.returncode}, expected {failure or 'success'}: {out[:400]}")
        return out

    def run(self, *args, **kwargs):
        return self.finish(self.start(*args), **kwargs)

    def pool_refusal(self):
        # Refresh preflight asks for a status basis in the same pool. Send a
        # minimal protocol-4 request to isolate the atomic admission decision.
        # ASCII and all lengths here fit in one varint.
        conn = http.client.HTTPConnection("127.0.0.1", int(self.url.rsplit(":", 1)[1]), timeout=2)
        try:
            cmd = b"\x04\x00\x08\x04pool\x00"
            inp = b"\x00\x01" + b"1" + bytes(8)
            conn.request("POST", "/api/v1", body=cmd + inp)
            res = conn.getresponse()
            body = res.read()
            check(b"planning pool busy" in body, (res.status, body[:140]))
        finally:
            conn.close()

    def new(self, name, **kwargs):
        self.run("workspace", "new", name, "--base", "head", **kwargs)

    def land(self, name, text):
        (self.ws(name) / "head.txt").write_text(text)
        self.run("land", "--agent", name, "--intent", "advance head", name)

    def refresh_lines(self, name):
        rows = []
        for log in self.logs:
            for line in log.read_text(errors="replace").splitlines():
                if not line.startswith("mochid: request id="):
                    continue
                row = dict(kv.split("=", 1) for kv in line.split() if "=" in kv)
                if row.get("kind") == "agent:refresh" and row.get("ws") == name:
                    rows.append(row)
        return rows

    def outcome(self, name, expected):
        rows = wait_for(lambda: self.refresh_lines(name), 2, "journal for " + name)
        check([r.get("outcome") for r in rows] == [expected], (name, expected, rows))
        return rows[0]

    def stopped(self, pid):
        check(self.proc.poll() is None and pid in children(self.proc.pid),
              "planner disappeared during parallel operation")
        return "T" in subprocess.check_output(
            ["ps", "-o", "state=", "-p", str(pid)], timeout=2, text=True)

    @contextmanager
    def held(self, name, attempts=1):
        """No other clients run between the marker and identifying the new child."""
        daemon = self.proc.pid
        old = children(daemon)
        mark = self.log().count("refresh planner=")
        p = self.start("refresh", name)
        try:
            def planning():
                check(p.poll() is None, "refresh ended before the fork could be stopped")
                return self.log().count("refresh planner=") > mark
            wait_for(planning, 5, "refresh planner marker")
            new = wait_for(lambda: children(daemon) - old, 2, "new planning child")
            check(len(new) == 1, "ambiguous planner children")
            pid = new.pop()
            check(os.getpgid(pid) == daemon, "child outside test daemon process group")
            os.kill(pid, signal.SIGSTOP)
            wait_for(lambda: self.stopped(pid), 1, "stopped planner")
            yield pid, p
            check(p.poll() is not None, "uncollected refresh reply")
            check(self.log().count("refresh planner=") == mark + attempts, "wrong refresh attempt count")
        finally:
            if p.poll() is None:
                p.kill()
                p.communicate(timeout=3)


def exercise(f):
    # The same numbered base is behind main before any held plan starts.
    with f.serve(cap_ms=5000):
        for name in ("timeout", "pool", "round", "stale", "limited", "fresh", "advance"):
            f.new(name)
        f.land("advance", "second\n")
        f.new("publish")
        for name in ("timeout", "round", "stale"):
            (f.ws(name) / "private-edit.txt").write_text("pending " + name + "\n")
        before = {name: files(f.ws(name)) for name in
                  ("timeout", "pool", "round", "stale", "limited")}
        disk = f.disk()

        with f.held("timeout") as (child, pending):
            f.pool_refusal()
            f.outcome("pool", "refused:pool-full")
            f.new("parallel", timeout=2)
            check((f.ws("parallel") / "head.txt").read_text() == "second\n",
                  "parallel checkout returned old head")
            check(f.stopped(child), "checkout waited for the refresh")
            # Never resume this child. The cap must terminate and reap it.
            f.finish(pending, failure="time cap", timeout=7)
            check(child not in children(f.proc.pid), "cap leaked a child")
            cap = f.outcome("timeout", "refused:time")
            check(cap.get("off_lane") == "true" and int(cap["plan_ms"]) >= 4900, cap)
        check(f.disk() == disk, "cap or pool refusal changed the store")

        # All pool and admission slots should now be available.
        f.run("refresh", "fresh")
        row = f.outcome("fresh", "answered")
        check(row.get("off_lane") == "true" and row.get("replan_ms") == "0", row)
        check((f.ws("fresh") / "head.txt").read_text() == "second\n",
              "fresh refresh failed to install current head")

    with f.serve(lands=1):
        with f.held("limited") as (child, pending):
            f.new("overflow", failure="too many landings", timeout=3)
            check("reason=land-queue-full" in f.log(), "missing admission refusal")
            check(f.stopped(child), "admission blocked on planner")
            os.kill(child, signal.SIGCONT)
            f.finish(pending)
            f.outcome("limited", "answered")
        f.new("recovered")

    with f.serve(lands=2):
        # The test binds a fresh port at restart. Prime its URL-specific
        # dictionary before the refusal and check every byte afterwards.
        for name in ("round", "stale"):
            f.run("workspace", "status", name)
            warm = files(f.ws(name))
            check(all(k == ".mochi/status-basis" or warm.get(k) == before[name].get(k)
                      for k in warm.keys() | before[name].keys()), "unexpected status edit")
            before[name] = warm
        # Two later turns exhaust this preparation's entire overtake allowance.
        with f.held("round") as (child, pending):
            f.new("one")
            f.new("two")
            check(f.stopped(child), "planner ended before full round")
            os.kill(child, signal.SIGCONT)
            f.finish(pending, failure="preparation overtaken")
            f.outcome("round", "refused:queue-full")

        committed = replacement(f, "stale", "publish", "third\n", "success")
        check((f.ws("stale") / ".mochi/base").read_text().strip() == "3",
              "replacement did not advance base")

    with f.serve():
        check(f.disk() == committed, "recovery replayed stale writes")
        f.new("restarted")
        check((f.ws("restarted") / "head.txt").read_text() == "third\n", "wrong recovered head")
        for name in ("timeout", "pool", "round"):
            actual = files(f.ws(name))
            changed = [k for k in actual.keys() | before[name].keys()
                       if actual.get(k) != before[name].get(k)]
            check(not changed, (name, "changed after refusal", changed))
        for name, outcome in (("timeout", "refused:time"), ("pool", "refused:pool-full"),
                              ("fresh", "answered"), ("limited", "answered"),
                              ("round", "refused:queue-full"), ("stale", "answered")):
            f.outcome(name, outcome)

    for name, mode in (("twice", "stale"), ("expired", "time")):
        with f.serve(lands=3, cap_ms=6500):
            f.new(name)
            f.new(name + "-publisher")
            (f.ws(name) / "private-edit.txt").write_text("pending " + name + "\n")
            f.run("workspace", "status", name)
            before = files(f.ws(name))
            committed = replacement(f, name, name + "-publisher", name + "\n", mode)
            check(files(f.ws(name)) == before, "refusal changed workspace or metadata")
            # A fresh user request in the very same workspace remains possible.
            f.run("refresh", name)
            expected = "moved twice\n" if mode == "stale" else name + "\n"
            check((f.ws(name) / "head.txt").read_text() == expected, "wrong final head")
            check((f.ws(name) / "private-edit.txt").read_text() == "pending " + name + "\n",
                  "lost private edit")
            check(f.disk() == committed, "fresh refresh wrote a second change")


def replacement(f, name, publisher, text, mode):
    """Move the generation with a real writer, then stop the replacement."""
    before = f.log().count("refresh planner=")
    start = time.monotonic()
    with f.held(name, attempts=2) as (child, pending):
        prior = f.disk()
        f.land(publisher, text)
        committed = f.disk()
        check(committed != prior and f.stopped(child), "publisher waited for refresh")
        if mode == "time":
            time.sleep(2)
        old = children(f.proc.pid)
        os.kill(child, signal.SIGCONT)
        wait_for(lambda: f.log().count("refresh planner=") >= before + 2, 4, "replacement")
        new = wait_for(lambda: children(f.proc.pid) - old, 2, "replacement child")
        check(len(new) == 1, "ambiguous replacement")
        retry = new.pop()
        check(os.getpgid(retry) == f.proc.pid, "replacement outside fixture")
        os.kill(retry, signal.SIGSTOP)
        wait_for(lambda: f.stopped(retry), 1, "stopped replacement")
        peer = name + "-peer"
        f.new(peer, timeout=3)
        check((f.ws(peer) / "head.txt").read_text() == text and f.stopped(retry),
              "checkout blocked on replacement")
        if mode == "stale":
            f.land(peer, "moved twice\n")
            check(f.stopped(retry) and f.disk() != committed, "second publisher blocked")
            committed = f.disk()
        if mode != "time":
            os.kill(retry, signal.SIGCONT)
        failure = {"stale": "Main changed during refresh", "time": "time cap"}.get(mode)
        f.finish(pending, failure=failure, timeout=7)
        row = f.outcome(name, "refused:" + mode if failure else "answered")
        check(int(row["replan_ms"]) > 0 and row["durable"] == "0", row)
        attempts = [dict(x.split("=", 1) for x in l.split() if "=" in x)
                    for l in f.log().splitlines() if "mapped-refresh attempt=" in l
                    and l.split("request_id=")[-1] == row["id"]]
        check([r["attempt"] for r in attempts] == ["1", "2"] and
              int(attempts[0]["gen"]) < int(attempts[1]["gen"]), attempts)
        if mode == "time":
            check(int(attempts[1]["budget_ms"]) <= 4500 and
                  int(row["ms"]) < 8000 and time.monotonic() - start < 9, row)
        if not failure:
            check((f.ws(name) / "head.txt").read_text() == text and
                  (f.ws(name) / "private-edit.txt").read_text() == "pending " + name + "\n",
                  "replacement lost edits")
        check(retry not in children(f.proc.pid), "replacement child leaked")
        check(f.disk() == committed, "replacement changed durable state")
        return committed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mochi", "--client", type=Path, default=os.getenv("MOCHI", BIN / "mochi"))
    parser.add_argument("--mochid", "--server", type=Path, default=os.getenv("MOCHID", BIN / "mochid"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mapped-writer-") as tmp:
        exercise(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve()))
    print("ok: parallel checkout, pool and lands limits, terminal timeout, "
          "fresh dispatch, overtake bound, bounded replacement, second move, expiry and restart")


if __name__ == "__main__":
    main()
