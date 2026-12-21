#!/usr/bin/env python3
"""Private stores only. Exercise real clients and writers, never a configured remote."""
import argparse
import concurrent.futures
import contextlib
import json
import os
from pathlib import Path
import socket
import statistics
import subprocess as sp
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "spec/.lake/build/bin"
KEYS = ("imports.py", "registry.py", "tests.py")
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
ENV.update(MOCHI_TOKEN="isolated", MOCHI_DISK_FLOOR="0", MOCHI_AUTO_UPGRADE="0",
           MOCHI_TELEMETRY="0", MOCHI_NO_MIRROR="1", MOCHI_RESOLVE_RETRY="0")


def stamp(root):
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}


class Case:
    def __init__(self, tmp, lane, m, d):
        self.root = Path(tmp)
        self.lane = lane
        self.m, self.d = m, d
        self.store = self.root / "server"
        self.store.mkdir()
        self.remote = []
        self.client = self.store if lane.startswith("local") else self.root / "client"
        self.client.mkdir(exist_ok=True)
        self.flags = ["--mapped" if lane.endswith("mapped") else "--no-mapped"]
        self.pid = None
        self.log = self.root / "daemon.log"
        self.token = self.root / "token"
        self.token.write_text("isolated\n")
        self.timings = []
        seed = self.root / "seed"
        seed.mkdir()
        for k in KEYS:
            (seed / k).write_text("base\n")
        for args in [["init"], ["snapshot", "--agent", "setup", str(seed)]]:
            sp.run([m, *args], cwd=self.store, env=ENV, check=True, capture_output=True)
        if self.client != self.store:
            with socket.socket() as sock:
                sock.bind(("127.0.0.1", 0))
                self.port = sock.getsockname()[1]
            self.remote = ["--remote", "http://127.0.0.1:" + str(self.port)]
            self.start()

    def start(self):
        cmd = [self.d, "serve", *self.flags, "--hot", "--port", str(self.port), "--token-file", self.token]
        if self.lane == "inetd":
            cmd = ["python3", ROOT / "tools/remote/inetd.py", self.d, self.store, str(self.port)]
        with self.log.open("a") as log:
            self.pid = sp.Popen(cmd, cwd=self.store, env=ENV, stdout=log, stderr=sp.STDOUT)
        for _ in range(300):
            assert self.pid.poll() is None, self.log.read_text()[-1600:]
            try:
                urllib.request.urlopen(self.remote[1] + "/api/project", timeout=.5).close()
                return
            except OSError:
                time.sleep(.05)
        raise AssertionError(self.log.read_text()[-2000:])

    def stop(self):
        if self.pid:
            self.pid.kill()
            self.pid.wait(timeout=10)

    def call(self, *args, expect=(0,), client=None, label=None):
        cmd = [client or self.m, *args, "--json", *self.flags, *self.remote]
        start = time.monotonic()
        p = sp.run(cmd, cwd=self.client, env=ENV, text=True, capture_output=True, timeout=90)
        ms = (time.monotonic() - start) * 1000
        if label:
            self.timings.append((label, round(ms, 2)))
        assert p.returncode in expect, (self.lane, args, p.returncode, p.stdout, p.stderr)
        try:
            obj = json.loads(p.stdout)
        except ValueError as e:
            raise AssertionError((args, p.stdout, p.stderr)) from e
        assert obj.get("exit", p.returncode) == p.returncode, obj
        return obj

    def ws(self, w):
        return self.client / "ws" / w

    def edit(self, w, text):
        for k in KEYS:
            (self.ws(w) / k).write_text(text)

    def split(self):
        for w in ["A", "B", "C", "D", "E"]:
            self.call("workspace", "new", w, "--base", "head")
        for w, path in zip("ABCD", [KEYS[0]]*2+[KEYS[1]]*2):
            (self.ws(w) / path).write_text(w+"\n")
            self.call("land", w, expect=(3,) if w in "BD" else (0,))
            if w == "B":
                first = self.conflict("claim", w, ["L3"])
        other = self.conflict("claim", "D", ["L5"], expect=(6,))
        assert other["owner"] == "B", other
        grown = self.conflict("claim", "B", ["L3"])
        assert grown["token"] == first["token"] and "L5" in grown["ids"], grown
        renewed = self.conflict("renew", "B", ["L3"])
        assert set(renewed["ids"]) == set(grown["ids"]), renewed
        self.call("refresh", "B")
        (self.ws("B") / KEYS[0]).write_text("B\n")
        (self.ws("B") / KEYS[1]).write_text("base\n")
        saved = stamp(self.ws("B"))
        args = ["resolve", *grown["ids"], "--workspace", "B"]
        done = self.call(*args)
        assert done["committed"], done
        assert self.conflict("status", "B", ["L3"])["ok"]
        assert not self.conflict("status", "B", ["L5"], expect=(5,))["ok"]
        assert not self.conflict("status", "D", ["L5"], expect=(5,))["ok"]
        # Undo the acknowledgement in this private fixture. Move head past
        # the successful resolve before the original caller resends its input.
        self.call("workspace", "new", "Next", "--base", "head")
        (self.ws("Next") / KEYS[0]).write_text("base\n")
        self.call("land", "Next")
        for path, content in saved.items():
            (self.ws("B") / path).write_bytes(content)
        frozen = self.durable(), stamp(self.ws("B"))
        r = self.call(*args, expect=(5,))
        assert r["status"] == "already_resolved" and not r["committed"], r
        assert any(x["status"] == "missing" for x in r["reconciliation"]), r
        assert frozen == (self.durable(), stamp(self.ws("B")))
        # The same inode in a subsequent conflict is a new episode.
        for w in ["U", "V"]:
            self.call("workspace", "new", w, "--base", "head")
            (self.ws(w) / KEYS[0]).write_text(w+"\n")
        self.call("land", "U")
        later = self.call("land", "V", expect=(3,))
        fresh = self.conflict("claim", "V", ["L"+str(later["change"])])
        assert fresh["token"] > first["token"], fresh

    def setup(self):
        for w in ("Phone", "Regex", "Email"):
            self.call("workspace", "new", w, "--base", "head")
        self.edit("Phone", "phone\n")
        self.edit("Regex", "regex\n")
        self.call("land", "Phone")
        r = self.call("land", "Regex", expect=(3,), label="flagged_land")
        self.l = "L" + str(r["change"])
        its = self.call("conflicts", expect=(0, 3, 4, 5))["items"]
        self.ids = [i["id"] for i in its if i["id"].startswith("F")]
        assert len(self.ids) == 3, its
        self.call("refresh", "Phone")
        self.edit("Phone", "regex\n")
        (self.ws("Regex") / "unlanded").write_text("local only\n")

    def conflict(self, op, w, ids, *flags, **kw):
        return self.call("conflict", op, *ids, "--workspace", w, *flags, **kw)

    def resolve(self, w, **kw):
        return self.call("resolve", *self.ids, self.l, "--workspace", w, **kw)

    def durable(self):
        return {f: (self.store / ".mochi" / f).read_bytes()
                for f in ("events.jsonl", "log", "objects")}

    def check(self, legacy=None):
        ids, l = self.ids, self.l
        # Same L through three disjoint-looking F seeds. One linearization point.
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            names = ["Phone", "Regex", "Email"]
            races = list(pool.map(lambda p: self.conflict("claim", p[0], [p[1]],
                              expect=(0, 6)), zip(names, ids)))
        assert sorted(x["status"] for x in races) == ["claimed", "contended", "contended"], races
        winner = next(r for r in races if r["status"] == "claimed")
        assert all(x["owner"] == winner["owner"] for x in races), races
        assert set(winner["ids"]) == set([l, *ids]), winner
        if self.pid:
            self.stop()
            self.start()
        w = winner["owner"]
        loser = next(n for n in names if n != w)
        recovered = self.conflict("claim", w, [l])
        assert recovered["token"] == winner["token"], recovered
        self.conflict("renew", w, [l], "--ttl", "20")
        before = self.durable()
        for op in ("renew", "release"):
            self.conflict(op, loser, ids, expect=(6,))
        assert self.resolve(loser, expect=(6,))["status"] == "contended"
        if legacy and self.remote:
            self.resolve(loser, client=legacy, expect=(6,))
        assert self.durable() == before
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            wait = pool.submit(self.call, "--no-mapped", "conflict", "wait", l,
                               "--workspace", loser, "--timeout", "8")
            time.sleep(.3)
            self.conflict("release", w, [l])
            state = wait.result(timeout=10)
            assert state["status"] == "open" and state["owner"] is None, state
        if self.lane == "local":
            # A peer accepts TCP and never speaks HTTP. The same deadline
            # covers both the project check and the status request.
            with socket.socket() as sock:
                sock.bind(("127.0.0.1", 0))
                sock.listen()
                url = f"http://127.0.0.1:{sock.getsockname()[1]}"
                t0 = time.monotonic()
                p = sp.run([self.m, "conflict", "wait", l, "--workspace", loser,
                            "--timeout", "1", "--remote", url, "--project-override", "--json"],
                           cwd=self.client, env=ENV, text=True, capture_output=True, timeout=5)
                assert time.monotonic()-t0 < 5 and p.returncode == 6, p
                assert json.loads(p.stdout)["status"] == "timeout", p
        old = self.conflict("claim", "Email", ids, "--ttl", "1")
        wake = self.conflict("wait", "Phone", [l], "--timeout", "8")
        assert wake["status"] == "open" and wake["owner"] is None, wake
        assert self.conflict("renew", "Email", ids, expect=(6,))["status"] == "expired"
        assert self.resolve("Email", expect=(6,))["status"] == "expired"
        lease = self.conflict("claim", "Phone", [l])
        assert lease["token"] > old["token"]
        assert self.conflict("release", "Email", ids, expect=(6,))["status"] == "contended"
        assert self.call("--no-mapped", "conflict", "wait", l, "--workspace", "Regex",
                         "--timeout", "0", expect=(6,))["status"] == "timeout"
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            waiting = pool.submit(self.conflict, "wait", "Regex", [l], "--timeout", "12")
            time.sleep(.35)
            result = self.resolve("Phone", label="winning_resolve")
            assert result["committed"] is True, result
            note = waiting.result(timeout=20)
        assert note["resolved_by"] == result["change"], note
        if self.pid:
            self.stop()
            self.start()
        self.retry(result)

    def retry(self, result, before=False, missing=False):
        frozen = self.durable(), stamp(self.ws("Regex"))
        retry = self.resolve("Regex", expect=(1,) if before else (5,) if missing else (0,), label="retry")
        if before:
            assert "unknown conflict" in retry["error"], retry
            self.call("conflicts", label="followup")
        else:
            assert retry["status"] == "already_resolved" and not retry["remaining"], retry
            assert retry["committed"] is False and retry["change"] is None, retry
            assert retry["resolved_by"] == result["change"], retry
            assert retry["reconciliation"] and all(r["status"] == ("missing" if missing else "preserved")
                    for r in retry["reconciliation"]), retry
            for ids in (self.ids, [self.l], [self.l, "F99999999"]):
                known = "F99999999" not in ids
                answer = self.call("resolve", *ids, "--workspace", "Regex",
                                  expect=((5,) if missing else (0,)) if known else (1,))
                assert answer["status"] == ("already_resolved" if known else "unknown"), answer
            assert frozen == (self.durable(), stamp(self.ws("Regex"))), "duplicate resolve mutated state"

    def concurrent(self):
        # No advance claim. Even simultaneous legacy-style requests append once.
        self.call("refresh", "Email")
        self.edit("Email", "regex\n")
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            replies = list(pool.map(lambda w: self.resolve(w, expect=(0, 5)), ["Email", "Phone"]))
        assert sum(bool(r["committed"]) for r in replies) == 1, replies
        done = next(r for r in replies if r["committed"])
        other = next(r for r in replies if not r["committed"])
        assert other["status"] == "already_resolved" and other["resolved_by"] == done["change"], replies
        self.retry(done)


@contextlib.contextmanager
def fixture(lane, m, d):
    with tempfile.TemporaryDirectory(prefix="mochi-coord-") as tmp:
        case = Case(tmp, lane, m, d)
        try:
            case.setup()
            yield case
        except Exception:
            if case.log.exists():
                print(case.log.read_text()[-1200:])
            raise
        finally:
            case.stop()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", type=Path, default=BIN / "mochi")
    ap.add_argument("--mochid", type=Path, default=BIN / "mochid")
    ap.add_argument("--before", type=Path)
    ap.add_argument("--before-daemon", type=Path)
    ap.add_argument("--lanes", nargs="+", default=["local", "local-mapped", "inetd", "loaded", "mapped"])
    ap.add_argument("--pairs", type=int, default=0)
    a = ap.parse_args()
    for lane in a.lanes:
        with fixture(lane, a.mochi, a.mochid) as c:
            c.check(a.before)
        with fixture(lane, a.mochi, a.mochid) as c:
            c.concurrent()
        with fixture(lane, a.mochi, a.mochid) as c:
            c.edit("Phone", "base\n")
            c.retry(c.resolve("Phone"), missing=True)
        with tempfile.TemporaryDirectory(prefix="mochi-split-") as tmp:
            split = Case(tmp, lane, a.mochi, a.mochid)
            try:
                split.split()
            finally:
                split.stop()
        print("PASS", lane, flush=True)
    if a.pairs:
        assert a.before and a.before_daemon
        for lane in a.lanes:
            samples = {"before": [], "after": []}
            for i in range(a.pairs):
                for prior in ([True, False] if i % 2 == 0 else [False, True]):
                    with fixture(lane, a.before if prior else a.mochi,
                                 a.before_daemon if prior else a.mochid) as c:
                        c.retry(c.resolve("Phone", label="winning_resolve"), before=prior)
                        samples["before" if prior else "after"].append(dict(c.timings))
            for k, values in samples.items():
                print(json.dumps({"lane": lane, "condition": k, "samples_ms": values,
                    "median_ms": {f: statistics.median(v[f] for v in values) for f in values[0]}}), flush=True)


if __name__ == "__main__":
    main()
