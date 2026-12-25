#!/usr/bin/env python3
"""Workspace names are reserved at the store, including concurrent clients."""
import concurrent.futures
import contextlib
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
M, D = (str(Path(p).resolve()) for p in sys.argv[1:3])
# MOCHI_AUTOMATION must not arrive from the caller: `mochi-suite-check` sets it for its
# own checkout, and an automation checkout is answered off the commit lane, which is
# exactly the path this case is about. Inherited, it made this gate read as failing on
# the box for every revision from 2130 to 2136.
ENV = {k: v for k, v in os.environ.items() if k != "MOCHI_AUTOMATION"}
ENV = dict(ENV, MOCHI_DISK_FLOOR="0", PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="6")
for key in ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHI_AUTO_UPGRADE", "MOCHI_UPGRADED",
            "MOCHI_MAPPED", "MOCHI_FOOTPRINT", "MOCHID_FOOTPRINT", "MOCHI_LEANFACTS"):
    ENV.pop(key, None)


def run(where, *args):
    return subprocess.run([M, *args], cwd=where, env=ENV, capture_output=True, timeout=60)


def ok(where, *args):
    r = run(where, *args)
    assert r.returncode == 0, (args, r.returncode, r.stdout, r.stderr)
    return r


def contents(store):
    return {name: (store / ".mochi" / name).read_bytes()
            if (store / ".mochi" / name).exists() else None
            for name in ("objects", "log", "events.jsonl")}


def refused(where, store, name, *opts):
    before = contents(store)
    r = run(where, "workspace", "new", name, "--base", "head", *opts)
    if r.returncode == 0:
        raise AssertionError("REPRODUCED: a fresh checkout silently adopted a live workspace ID")
    assert r.returncode == 1, (r.returncode, r.stdout, r.stderr)
    assert b"--adopt" in r.stdout + r.stderr, (r.stdout, r.stderr)
    if "--json" in opts:
        j = json.loads(r.stdout)
        assert j["ok"] is False and j["exit"] == 1 and not r.stderr, j
    assert not (where / "ws" / name).exists(), "refusal wrote a checkout"
    assert contents(store) == before, "refusal changed the store or event log"


@contextlib.contextmanager
def daemon(store, mode):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    args = ([sys.executable, str(ROOT / "tools/remote/inetd.py"), D, str(store), str(port)]
            if mode == "socket" else
            [D, "serve", "--no-children", "--port", str(port),
             "--mapped" if mode == "mapped" else "--no-mapped"])
    # Keep the current --mapped spelling; the daemon's opt-in policy also
    # accepts MOCHID_FOOTPRINT=1. Verify the actual footprint route below.
    mode_env = dict(ENV, MOCHID_FOOTPRINT="1") if mode == "mapped" else ENV
    with tempfile.TemporaryFile() as log:
        p = subprocess.Popen(args, cwd=store, env=mode_env, stdout=log, stderr=log,
                             start_new_session=True)
        try:
            for _ in range(500):
                assert p.poll() is None, f"{mode} stopped during boot"
                log.seek(0)
                if b"ready" in log.read():
                    break
                time.sleep(.02)
            else:
                raise AssertionError(f"{mode} did not become ready")
            if mode == "mapped":
                log.seek(0)
                assert b"footprint metadata" in log.read(), "mapped test used loaded mode"
            yield f"http://127.0.0.1:{port}"
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGTERM)
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()


def fixture(top):
    store, src = top / "store", top / "src"
    store.mkdir(parents=True)
    src.mkdir()
    (src / "a.txt").write_bytes(b"base\n\x00\xff\n")
    ok(store, "init")
    ok(store, "snapshot", "--agent", "setup", str(src))
    return store


def remote(top, mode):
    store = fixture(top)
    clients = [top / f"client-{i}" for i in range(7)]
    for c in clients:
        c.mkdir()
    with daemon(store, mode) as url:
        rem = ("--remote", url)
        ok(clients[0], "workspace", "new", "live", "--base", "1", *rem)
        own = clients[0] / "ws/live/a.txt"
        own.write_bytes(b"the original holder's real unlanded edit\n\x00\xfe")
        own_before = own.read_bytes()
        refused(clients[1], store, "live", *rem)
        refused(clients[1], store, "live", "--json", *rem)
        assert own.read_bytes() == own_before
        # Explicit reuse is opt-in, but may never overwrite an existing local checkout.
        ok(clients[1], "workspace", "new", "live", "--base", "1", "--adopt", *rem)
        before = contents(store)
        r = run(clients[1], "workspace", "new", "live", "--base", "1", "--adopt", *rem)
        assert r.returncode == 1 and contents(store) == before
        # --from is also explicit and must still carry the source's actual edit.
        ok(clients[2], "workspace", "new", "source", "--base", "1", *rem)
        (clients[2] / "ws/source/a.txt").write_bytes(b"carried from source\n")
        ok(clients[2] / "ws/source", "workspace", "new", "live", "--base", "1",
           "--from", "source", *rem)
        assert (clients[2] / "ws/live/a.txt").read_bytes() == b"carried from source\n"
        assert own.read_bytes() == own_before
        # An explicit first creation must reserve its previously unused name too.
        ok(clients[6], "workspace", "new", "opted-first", "--base", "1", "--adopt", *rem)
        refused(clients[5], store, "opted-first", *rem)
        # Both requests may have planned on the same generation. Only one can reserve.
        def race(c):
            return run(c, "workspace", "new", "race", "--base", "head", *rem)
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            results = list(pool.map(race, clients[3:5]))
        assert sorted(r.returncode for r in results) == [0, 1], results
        events = [json.loads(l) for l in (store / ".mochi/events.jsonl").read_text().splitlines()]
        assert sum(e.get("event") == "workspace_new" and e.get("workspace") == "race"
                   for e in events) == 1
    # Reservation survives daemon restart; it ends on workspace_rm, not on disconnect.
    with daemon(store, mode) as url:
        rem = ("--remote", url)
        refused(clients[5], store, "live", *rem)
        # The target override must reach status, without authorizing edit loss.
        before = contents(store)
        r = run(clients[0], "workspace", "rm", "live", "--project-override", *rem)
        assert r.returncode == 1 and b"unlanded" in r.stdout + r.stderr
        assert own.read_bytes() == own_before and contents(store) == before
        # The same physical store was restarted on a fresh ephemeral URL.
        ok(clients[1], "workspace", "rm", "live", "--project-override", *rem)
        ok(clients[5], "workspace", "new", "live", "--base", "1", *rem)
        assert own.read_bytes() == own_before
        # A malformed registry cannot be interpreted as an empty one.
        with (store / ".mochi/events.jsonl").open("ab") as f:
            f.write(b"not-json\n")
        before = contents(store)
        r = run(clients[6], "workspace", "new", "unverified", "--base", "1", *rem)
        assert r.returncode == 1 and contents(store) == before
        assert not (clients[6] / "ws/unverified").exists()
    print(f"PASS workspace name ownership: {mode}", flush=True)


def local(top, reader):
    store = fixture(top)
    ok(store, "workspace", "new", "live", "--base", "1", reader)
    own = store / "ws/held-aside/a.txt"
    (store / "ws/live").rename(store / "ws/held-aside")
    own.write_bytes(b"local holder's unlanded bytes\n")
    refused(store, store, "live", reader)
    ok(store, "workspace", "new", "live", "--base", "1", "--adopt", reader)
    ok(store, "workspace", "rm", "live", reader)
    ok(store, "workspace", "new", "live", "--base", "1", reader)
    assert own.read_bytes() == b"local holder's unlanded bytes\n"
    print(f"PASS workspace name ownership: local {reader}", flush=True)


try:
    with tempfile.TemporaryDirectory(prefix="mochi-wsnew-holder-") as t:
        top = Path(t)
        for mode in ("socket", "loaded", "mapped"):
            remote(top / mode, mode)
        for reader in ("--no-mapped", "--mapped"):
            local(top / reader, reader)
except AssertionError as e:
    print(str(e), file=sys.stderr)
    sys.exit(1)
print("workspace new holder regression: PASS (3 daemon modes, 2 local readers)")
