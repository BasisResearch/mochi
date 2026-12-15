#!/usr/bin/env python3
"""Compare local and HTTP log bytes on ONE store, in both reader modes.

Usage: python3 tools/log_parity_test.py [MOCHI [MOCHID]]
Optional binary arguments let this regression demonstrate the old failure.
"""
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


def differential(store, label, server_mode):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    token = store.parent / "token"
    token.write_text(ENV["MOCHI_TOKEN"])
    before = {p: (store / ".mochi" / p).read_bytes() for p in ("objects", "log")}
    with tempfile.TemporaryFile() as log:
        server = subprocess.Popen([D, "serve", "--port", str(port), "--token-file", str(token),
                                   "--no-children", server_mode],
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
                            assert reply.read() == remote.stdout, "legacy CLI log lost merge rows"
                    if json_flag:
                        payload = json.loads(remote.stdout)
                        assert "changes" in payload
                        if label in ("populated", "merge"):
                            assert len(payload["changes"]) == (28 if label == "populated" else 4)
                            merges = [c for c in payload["changes"] if c["intent"] == "merge heads"]
                            assert len(merges) == 1 and merges[0]["landed"]
                            assert merges[0]["deps"] == ([25, 26] if label == "populated" else [2, 3])
                        if label == "populated":
                            assert any(not c["landed"] for c in payload["changes"])
                    elif label in ("populated", "merge") and opts != ["-n", "0"]:
                        lines = remote.stdout.decode().splitlines()
                        ids = [int(line.split()[0]) for line in lines]
                        total, merge_id = (27, 27) if label == "populated" else (4, 4)
                        assert len(ids) == min(int(opts[1]) if opts else 20, total), ids
                        assert ids == sorted(ids, reverse=True) and ids[0] == merge_id, ids
                        assert "merge heads" in lines[0], lines[0]
                    elif label == "empty" or opts == ["-n", "0"]:
                        assert remote.stdout == b"no changes\n", remote.stdout
                    for mode in ("--no-mapped", "--mapped"):
                        local = run(store, *args, mode)
                        assert (local.returncode, local.stdout, local.stderr) == (
                            remote.returncode, remote.stdout, remote.stderr), (
                            label, server_mode, mode, args,
                            "local", local.returncode, local.stdout, local.stderr,
                            "remote", remote.returncode, remote.stdout, remote.stderr)
                        comparisons += 1
            for p, b in before.items():
                assert (store / ".mochi" / p).read_bytes() == b, f"log wrote {p}"
            print(f"ok: {label}, daemon {server_mode}, {comparisons} byte comparisons", flush=True)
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
    checked(store, "init")
    src = store / "src"
    src.mkdir()
    (src / "p.txt").write_text("base\n")
    checked(store, "snapshot", "--agent", "setup", str(src))
    for i in range(24):
        (src / "p.txt").write_text(f"edit {i}\n")
        checked(store, "snapshot", "--agent", "alice <alice@example.test>",
                "--intent", f"edit {i}\n" + "x" * 175, str(src))
    # A second head with a disjoint addition, then an internal merge (visible in log).
    (src / "p.txt").write_text("base\n")
    (src / "branch.txt").write_text("branch\n")
    checked(store, "snapshot", "--on", "1", "--agent", "bob", str(src))
    checked(store, "merge", "26")
    checked(store, "merge-heads", "--agent", "setup", "--intent", "merge heads")
    # Submitted but unlanded: JSON includes it; human log does not.
    checked(store, "snapshot", "--on", "1", "--agent", "pending", str(src))
    for mode in ("--no-mapped", "--footprint"):
        differential(store, "populated", mode)
    empty = Path(tmp) / "empty"
    empty.mkdir()
    checked(empty, "init")
    for mode in ("--no-mapped", "--footprint"):
        differential(empty, "empty", mode)
    # The incident's minimal four-change shape: retain the fourth, merge row.
    tiny = Path(tmp) / "merge"
    tiny.mkdir()
    checked(tiny, "init")
    checked(tiny, "snapshot", "--agent", "setup", str(src))
    for who in ("alice", "bob"):
        checked(tiny, "workspace", "new", who, "--base", "1")
        checked(tiny, "land", "--agent", who, who)
    checked(tiny, "merge-heads", "--agent", "lead")
    for mode in ("--no-mapped", "--footprint"):
        differential(tiny, "merge", mode)
print("log parity: mismatches 0 (96 byte comparisons)")
