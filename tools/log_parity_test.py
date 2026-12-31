#!/usr/bin/env python3
"""Compare local and HTTP log bytes on ONE store, in both reader modes.

Usage: python3 tools/log_parity_test.py [MOCHI [MOCHID]]
Optional binary arguments let this regression demonstrate the old failure.
"""
from fuzz.checked_genesis import genesis
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / "spec/.lake/build/bin"
M = str(Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else str(BIN / "mochi")
D = str(Path(sys.argv[2]).resolve()) if len(sys.argv) > 2 else str(BIN / "mochid")
ENV = dict(os.environ, MOCHI_TOKEN="log-parity-test", MOCHI_MAPPED="0")
for key in ("MOCHI_REMOTE", "MOCHI_AUTO_UPGRADE", "MOCHI_FOOTPRINT"):
    ENV.pop(key, None)


def run(store, *args):
    return subprocess.run([M, *args], cwd=store, env=ENV,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)


def checked(store, *args):
    r = run(store, *args)
    assert r.returncode == 0, (args, r.returncode, r.stdout, r.stderr)
    return r.stdout


def differential(store, label, pool):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    token = store.parent / "token"
    token.write_text(ENV["MOCHI_TOKEN"])
    before = {p: (store / ".mochi" / p).read_bytes() for p in ("objects", "log")}
    with tempfile.TemporaryFile() as log:
        server = subprocess.Popen([D, "serve", "--port", str(port), "--token-file", str(token),
                                   "--plan-pool", str(pool)],
                                  cwd=store, env=ENV, stdout=log, stderr=log)
        try:
            for _ in range(600):
                assert server.poll() is None, "daemon exited before ready"
                log.seek(0)
                if b"ready on" in log.read():
                    break
                time.sleep(0.05)
            else:
                raise AssertionError("daemon startup timed out")
            comparisons = 0
            for opts in ([], ["-n", "0"], ["-n", "1"], ["-n", "100"]):
                for json_flag in ([], ["--json"]):
                    args = ["log", *opts, *json_flag]
                    remote = run(store, *args, "--remote", url)
                    assert remote.returncode == 0 and not remote.stderr, (
                        "remote", args, remote.returncode, remote.stderr)
                    if not json_flag and opts == ["-n", "100"]:
                        request = urllib.request.Request(url + "/api/cli/log/100", headers={
                            "Authorization": "Bearer " + ENV["MOCHI_TOKEN"]})
                        with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(
                                request, timeout=10) as reply:
                            assert reply.read() == remote.stdout, "CLI log lost checked rows"
                    if json_flag:
                        payload = json.loads(remote.stdout)
                        assert "changes" in payload
                        rows = payload["changes"]
                        limit = int(opts[1]) if opts else 0
                        # A limited log is newest first, the whole log oldest first.
                        want = (list(range(label, 0, -1))[:limit] if limit else
                                list(range(1, label + 1)))
                        assert [c["id"] for c in rows] == want, rows
                        assert all(c["landed"] and c["intent"] != "pending" for c in rows)
                        assert all(c["deps"] == [c["id"] - 1] for c in rows if c["id"] > 1)
                    elif opts != ["-n", "0"]:
                        lines = remote.stdout.decode().splitlines()
                        ids = [int(line.split()[0]) for line in lines]
                        count = min(int(opts[1]) if opts else 20, label)
                        assert ids == list(range(label, label-count, -1)), ids
                        if label > 1:
                            assert f"edit {label}" in lines[0], lines[0]
                    else:
                        assert remote.stdout == b"no changes\n", remote.stdout
                    local = run(store, *args)
                    assert (local.returncode, local.stdout, local.stderr) == (
                        remote.returncode, remote.stdout, remote.stderr), (
                        label, pool, args,
                        "local", local.returncode, local.stdout, local.stderr,
                        "remote", remote.returncode, remote.stdout, remote.stderr)
                    comparisons += 1
            for p, b in before.items():
                assert (store / ".mochi" / p).read_bytes() == b, f"log wrote {p}"
            print(f"ok: {label}, daemon {pool}, {comparisons} byte comparisons", flush=True)
        finally:
            server.terminate()
            try:
                server.wait(timeout=10)
            except subprocess.TimeoutExpired:
                server.kill()
                server.wait()


with tempfile.TemporaryDirectory(prefix="mochi-log-parity-") as tmp:
    store = Path(tmp) / "store"
    store.mkdir()
    src = Path(tmp) / "src"
    src.mkdir()
    (src / "p.txt").write_text("base\n")
    ENV.update(genesis(M, D, store, src))
    for who in ("alice", "pending"):
        checked(store, "workspace", "new", who, "--base", "1")
    for count in (1, 4, 28):
        if count > 1:
            start = 2 if count == 4 else 5
            for i in range(start, count + 1):
                (store / "ws/alice/p.txt").write_text(f"edit {i}\n")
                checked(store, "land", "--agent", "alice <alice@example.test>",
                        "--intent", f"edit {i}\n" + "x" * 175, "alice")
            (store / "ws/pending/p.txt").write_text("private\n")
            refused = run(store, "land", "--intent", "pending", "pending")
            assert refused.returncode == 1 and b"private proposal" in refused.stderr, refused
        for pool in (1, 2):
            differential(store, count, pool)
print("log parity: mismatches 0 (96 byte comparisons)")
