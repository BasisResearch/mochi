#!/usr/bin/env python3
"""Private stores only. Exercise real clients and writers, never a configured remote.

A checked store never publishes a conflict, so the item to coordinate on is the one kind a
migration can carry over: an archived stale landing. Its author's workspace is `right`."""
import argparse
import concurrent.futures
import contextlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess as sp
import tempfile
import time
import urllib.request
import sys
from fuzz.checked_genesis import genesis

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "spec/.lake/build/bin"
KEYS = ("imports.py", "registry.py", "tests.py")
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
ENV.update(MOCHI_TOKEN="isolated", MOCHI_DISK_FLOOR="0", MOCHI_AUTO_UPGRADE="0",
           MOCHI_NO_MIRROR="1")


def stamp(root):
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}


class Case:
    def __init__(self, tmp, lane, m, d, seed):
        self.root = Path(tmp)
        self.lane = lane
        self.m, self.d = m, d
        self.store = self.root / "server"
        self.remote = []
        self.client = self.store if lane.startswith("local") else self.root / "client"
        self.client.mkdir(exist_ok=True)
        self.pid = None
        self.log = self.root / "daemon.log"
        self.token = self.root / "token"
        self.token.write_text("isolated\n")
        shutil.copytree(seed, self.store, dirs_exist_ok=True)
        if self.client != self.store:
            with socket.socket() as sock:
                sock.bind(("127.0.0.1", 0))
                self.port = sock.getsockname()[1]
            self.remote = ["--remote", "http://127.0.0.1:" + str(self.port)]
            self.start()

    def start(self):
        cmd = [self.d, "serve", "--port", str(self.port), "--token-file", self.token]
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

    def call(self, *args, expect=(0,)):
        cmd = [self.m, *args, "--json", *self.remote]
        p = sp.run(cmd, cwd=self.client, env=ENV, text=True, capture_output=True, timeout=90)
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

    def lost_reply(self):
        """A resolve whose reply was lost, resent after main moved on, changes nothing."""
        first = self.conflict("claim", "Phone", [self.l])
        renewed = self.conflict("renew", "Phone", [self.l])
        assert renewed["token"] == first["token"] and renewed["ids"] == [self.l], renewed
        self.edit("Phone", "regex\n")
        saved = stamp(self.ws("Phone"))
        done = self.call("resolve", self.l, "--workspace", "Phone")
        assert done["committed"], done
        # Undo the acknowledgement in this private fixture. Move head past the
        # successful resolve before the original caller resends its input.
        self.call("workspace", "new", "Next", "--base", "head")
        (self.ws("Next") / KEYS[0]).write_text("base\n")
        self.call("land", "Next")
        for path, content in saved.items():
            (self.ws("Phone") / path).write_bytes(content)
        frozen = self.durable(), stamp(self.ws("Phone"))
        r = self.call("resolve", self.l, "--workspace", "Phone", expect=(5,))
        assert r["status"] == "already_resolved" and not r["committed"], r
        assert r["resolved_by"] == done["change"], r
        assert frozen == (self.durable(), stamp(self.ws("Phone")))
        assert not self.conflict("claim", "Email", [self.l], expect=(5,))["ok"]

    def setup(self):
        for w in ("Phone", "right", "Email"):
            self.call("workspace", "new", w, "--base", "head")
        its = self.call("conflicts")["items"]
        self.l = "L3"
        self.ids = [i["id"] for i in its if i["open"]]
        assert self.ids == [self.l], its
        (self.ws("right") / "unlanded").write_text("local only\n")

    def conflict(self, op, w, ids, *flags, **kw):
        return self.call("conflict", op, *ids, "--workspace", w, *flags, **kw)

    def resolve(self, w, **kw):
        return self.call("resolve", *self.ids, "--workspace", w, **kw)

    def durable(self):
        return {f: (self.store / ".mochi" / f).read_bytes()
                for f in ("events.jsonl", "log", "objects") if (self.store / ".mochi" / f).exists()}

    def check(self):
        ids, l = self.ids, self.l
        # Three workspaces race for one landing. One linearization point.
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            names = ["Phone", "right", "Email"]
            races = list(pool.map(lambda w: self.conflict("claim", w, ids,
                              expect=(0, 6)), names))
        assert sorted(x["status"] for x in races) == ["claimed", "contended", "contended"], races
        winner = next(r for r in races if r["status"] == "claimed")
        assert all(x["owner"] == winner["owner"] for x in races), races
        assert winner["ids"] == ids, winner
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
        assert self.durable() == before
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            wait = pool.submit(self.call, "conflict", "wait", l,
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
        assert self.call("conflict", "wait", l, "--workspace", "right",
                         "--timeout", "0", expect=(6,))["status"] == "timeout"
        with concurrent.futures.ThreadPoolExecutor(1) as pool:
            waiting = pool.submit(self.conflict, "wait", "right", [l], "--timeout", "12", expect=(5,))
            time.sleep(.35)
            result = self.resolve("Phone")
            assert result["committed"] is True, result
            note = waiting.result(timeout=20)
        assert note["resolved_by"] == result["change"], note
        if self.pid:
            self.stop()
            self.start()
        self.retry(result)

    def retry(self, result):
        """Another caller, or a repeated one, learns who resolved it and changes nothing.
        A migration does not carry the audit events that would tie the archived landing to
        its workspace, so the reply says so and never claims that edit was preserved."""
        frozen = self.durable(), stamp(self.ws("right"))
        for ids in (self.ids, self.ids, [self.l, "F99999999"]):
            known = "F99999999" not in ids
            answer = self.call("resolve", *ids, "--workspace", "right", expect=(5,) if known else (1,))
            assert answer["status"] == ("already_resolved" if known else "unknown"), answer
            assert answer["committed"] is False and answer["change"] is None, answer
            if known:
                assert not answer["remaining"] and answer["resolved_by"] == result["change"], answer
                assert [r["status"] for r in answer["reconciliation"]] == ["uncertain"], answer
        assert frozen == (self.durable(), stamp(self.ws("right"))), "duplicate resolve mutated state"

    def concurrent(self):
        # No advance claim. Even simultaneous legacy-style requests append once.
        for w in ("Email", "Phone"):
            self.edit(w, "regex\n")
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            replies = list(pool.map(lambda w: self.resolve(w, expect=(0, 5)), ["Email", "Phone"]))
        assert sum(bool(r["committed"]) for r in replies) == 1, replies
        done = next(r for r in replies if r["committed"])
        other = next(r for r in replies if not r["committed"])
        assert other["status"] == "already_resolved" and other["resolved_by"] == done["change"], replies
        self.retry(done)


@contextlib.contextmanager
def fixture(lane, m, d, seed):
    with tempfile.TemporaryDirectory(prefix="mochi-coord-") as tmp:
        case = Case(tmp, lane, m, d, seed)
        try:
            case.setup()
            yield case
        except Exception:
            if case.log.exists():
                print(case.log.read_text()[-1200:])
            raise
        finally:
            case.stop()


def seed_store(root, m, d):
    """Landing 3 edited two files on change 1, having read the file landing 2 changed."""
    source = root / "source"
    source.mkdir()
    for k in KEYS:
        (source / k).write_text("base\n")
    ENV.update(genesis(m, d, root / "seed", source, stale=(
        {KEYS[0]: b"left\n"}, {k: b"regex\n" for k in KEYS[1:]}, KEYS[0])))
    return root / "seed"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", type=Path, default=BIN / "mochi")
    ap.add_argument("--mochid", type=Path, default=BIN / "mochid")
    ap.add_argument("--lanes", nargs="+", default=["local", "serve"])
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="mochi-coord-seed-") as tmp:
        seed = seed_store(Path(tmp), a.mochi, a.mochid)
        for lane in a.lanes:
            with fixture(lane, a.mochi, a.mochid, seed) as c:
                c.check()
            with fixture(lane, a.mochi, a.mochid, seed) as c:
                c.concurrent()
            with fixture(lane, a.mochi, a.mochid, seed) as c:
                c.edit("Phone", "base\n")  # drops the archived edit
                c.retry(c.resolve("Phone"))
            with fixture(lane, a.mochi, a.mochid, seed) as c:
                c.lost_reply()
            print("PASS", lane, flush=True)


if __name__ == "__main__":
    main()
