#!/usr/bin/env python3
"""CLI GET routes of the daemon, against the local client on the same store.
Usage: cli_get_modes_test.py [MOCHI] [MOCHID]. Uses private loopback fixtures.
"""
import contextlib
import http.client
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / "spec/.lake/build/bin"
M = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else str(BIN / "mochi")
D = str(Path(sys.argv[2]).resolve()) if len(sys.argv) > 2 else str(BIN / "mochid")
ENV = dict(os.environ, MOCHI_DISK_FLOOR="0", PYTHONDONTWRITEBYTECODE="1")
for key in ("MOCHI_TOKEN", "MOCHI_REMOTE", "MOCHI_AUTO_UPGRADE", "MOCHI_UPGRADED",
            "MOCHI_MAPPED", "MOCHI_FOOTPRINT", "MOCHID_FOOTPRINT"):
    ENV.pop(key, None)


def checked(store, *args):
    r = subprocess.run([M, *args], cwd=store, env=ENV, capture_output=True, timeout=30)
    assert r.returncode == 0, (args, r.returncode, r.stdout, r.stderr)
    return r.stdout


@contextlib.contextmanager
def server(store):
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    args = [D, "serve", "--port", str(port)]
    with tempfile.TemporaryFile() as log:
        p = subprocess.Popen(args, cwd=store, env=ENV, stdout=log, stderr=log,
                             start_new_session=True)
        try:
            for _ in range(300):
                assert p.poll() is None, "the daemon exited before ready"
                log.seek(0)
                if b"ready" in log.read():
                    break
                time.sleep(0.02)
            else:
                raise AssertionError("daemon startup timeout")
            yield port
        finally:
            # Only this test's private process group.
            import signal
            os.killpg(p.pid, signal.SIGTERM) if p.poll() is None else None
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()


def request(port, method, path):
    with contextlib.closing(http.client.HTTPConnection("127.0.0.1", port, timeout=20)) as c:
        c.request(method, path, body=b"")
        r = c.getresponse()
        return r.status, tuple(r.getheaders()), r.read()


def check(store, populated):
    cases = [("GET", p) for p in (
        "/api/cli/log-all/2", "/api/cli/log-all/0", "/api/cli/log-json",
        "/api/cli/log/2", "/api/cli/log/100?fresh=1", "/api/cli/raw/lib.py",
        "/api/cli/raw/sp%20ace/%CE%BB.txt", "/api/cli/raw/binary.dat",
        "/api/cli/change/1", "/api/cli/change/4", "/api/cli/change/999",
        "/api/cli/raw/missing", "/api/forge/history/lib.py",
        "/api/forge/blame/lib.py", "/api/forge/history/sp%20ace/%CE%BB.txt",
        "/api/forge/blame/sp%20ace/%CE%BB.txt", "/api/forge/history/missing",
        "/api/forge/blame/missing", "/api/cli/log-all/invalid")]
    cases.append(("POST", "/api/cli/log-all/2"))
    commands = [("log", "-n", "2"), ("log", "-n", "0"), ("log", "--json"),
                ("history", "lib.py"), ("history", "lib.py", "--json"),
                ("blame", "lib.py"), ("blame", "lib.py", "--json"),
                ("show", "lib.py"), ("show", "1")]
    before = {n: (store / ".mochi" / n).read_bytes()
              for n in ("objects", "log", "events.jsonl") if (store / ".mochi" / n).exists()}
    with server(store) as port:
        replies = [request(port, *case) for case in cases]
        assert replies[0][0] == 200, ("complete log", replies[0])
        assert replies[2][0] == 200, ("JSON log", replies[2])
        if populated:
            assert replies[0][2].splitlines()[0].split()[0] == b"4", "fourth row lost"
            assert len(replies[0][2].splitlines()) == 2
            assert len(json.loads(replies[2][2])["changes"]) == 4
            assert replies[7][2] == b"\x00binary\xff", "raw bytes changed"
            assert all(replies[i][0] == 200 for i in (5, 6, 7, 8, 9, 12, 13, 14, 15)), [(i, r[0], r[2][:70]) for i, r in enumerate(replies) if r[0] != 200]
            served = [checked(store.parent, *cmd, "--remote", f"http://127.0.0.1:{port}")
                      for cmd in commands]
            assert b"return 10" in served[5], "blame contents missing"
        assert replies[10][0] == 404 and replies[11][0] == 404, "missing reads must be 404"
        assert replies[-1][0] != 200, "POST incorrectly admitted as a GET"
        # Asking again gives the same answer, from the daemon's kept replies too.
        for case, left, right in zip(cases, replies, [request(port, *case) for case in cases]):
            assert left == right, (store.name, case, left, right)
    if populated:
        for cmd, remote in zip(commands, served):
            if cmd[0] in ("history", "blame") or cmd[0] == "show" and len(cmd) == 2 and cmd[1].isdigit():
                continue  # only a server answers it
            local = checked(store, *cmd)
            assert remote == local, (cmd, "served", remote, "local", local)
    for name, data in before.items():
        assert (store / ".mochi" / name).read_bytes() == data, f"GET changed {name}"
    print(f"PASS {store.name}: {len(cases)} repeated HTTP replies, "
          f"{len(commands) if populated else 0} CLI comparisons with the local client", flush=True)


with tempfile.TemporaryDirectory(prefix="mochi-cli-get-modes-") as tmp:
    base = Path(tmp)
    src = base / "src"
    (src / "sp ace").mkdir(parents=True)
    (src / "lib.py").write_text("def answer():\n    return 1\n")
    (src / "sp ace/λ.txt").write_text("unicode path\n")
    (src / "binary.dat").write_bytes(b"\x00binary\xff")
    store = base / "populated"
    store.mkdir()
    ENV.update(genesis(M, D, store, src))
    for who in ("alice", "bob"):
        checked(store, "workspace", "new", who, "--base", "1")
    (store / "ws/alice/lib.py").write_text("def answer():\n    return 10\n")
    (store / "ws/bob/sp ace/λ.txt").write_text("bob's edit\n")
    checked(store, "land", "alice")
    checked(store, "refresh", "bob")
    checked(store, "land", "bob")
    (store / "ws/bob/note").write_text("fourth change")
    checked(store, "land", "bob")
    check(store, True)
    empty = base / "empty"
    empty.mkdir()
    source = base / "blank"
    source.mkdir()
    ENV.update(genesis(M, D, empty, source))
    check(empty, False)
print("CLI GET parity: mismatches 0")
