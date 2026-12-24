#!/usr/bin/env python3
"""Real LeanFacts + private HTTP daemon tests for pre-publication merge checks."""
import hashlib
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request
import urllib.error

ROOT = Path(__file__).resolve().parent.parent
M = ROOT / "spec/.lake/build/bin/mochi"
D = ROOT / "spec/.lake/build/bin/mochid"
LF = ROOT / "spec/.lake/build/bin/leanfacts"
DRIVER = ROOT / "tools/checked_refresh.py"
ENV = {k: v for k, v in os.environ.items() if k not in
       ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHI_CHECKED_HEAD", "MOCHI_JOINED_RECEIPT", "MOCHI_FOOTPRINT", "MOCHI_MAPPED", "MOCHID_FOOTPRINT")}
ENV.update(MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1")


def call(args, cwd, *, env=ENV, codes=(0,)):
    result = subprocess.run([str(a) for a in args], cwd=cwd, env=env, capture_output=True, text=True)
    assert result.returncode in codes, (args, result.returncode, result.stdout[-3000:], result.stderr[-3000:])
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def core(store, audit=False):
    return {p: digest(store / ".mochi" / p) for p in
            (["objects", "log", "events.jsonl"] if audit else ["objects", "log"])}


def files(root):
    return {str(p.relative_to(root)): digest(p) for p in root.rglob("*") if p.is_file()}


def nat(n):
    return bytes([n]) if n < 128 else bytes([n % 128 + 128]) + nat(n // 128)


def string(s):
    return nat(len(s)) + b"".join(nat(ord(c)) for c in s)


def raw_post(url, cmd, *, base=b"", evidence=b""):
    # Public protocol 4, independently encoded: bypass every new CLI guard.
    inp = b"\0" + nat(len(base)) + base + b"\0\0\0\0" + nat(len(evidence)) + evidence + b"\0\0\0"
    request = urllib.request.Request(url + "/api/v1", data=b"\4\0" + cmd + inp, method="POST")
    try:
        with urllib.request.urlopen(request) as reply:
            return reply.read()
    except urllib.error.HTTPError as error:
        return error.read()


def raw_matrix(url, store, client, heads):
    before, workspace = core(store, audit=True), files(client / "ws/target")
    commands = [b"\0" + string("raw-denied") + b"\0\0",
                b"\10" + string("target") + b"\0",
                b"\6" + string("F1") + string("target") + b"\0",
                b"\7" + string("F1") + string("target") + b"\0"]
    good = dict(ok=True, meaning_exact=True, statements_changed=[], spec_defs_changed=[],
                approved_changed=[], meaning_changed=[])
    valid_shape = dict(mochi_joined_check=2, baseline=1, heads=list(map(int, heads)),
                       checks=[dict(at=int(n), verdict=good) for n in ["1", *heads]])
    invalid = [b"", b"{}", b"not json", b'{"mochi_joined_check":1}']
    for key, value in (("heads", [999]), ("checks", []), ("baseline", 0)):
        invalid.append(json.dumps(dict(valid_shape, **{key: value}), separators=(",", ":")).encode())
    for field in ("statements_changed", "spec_defs_changed", "approved_changed", "meaning_changed", "meaning_exact", "ok"):
        bad_verdict = dict(good, **{field: False if field in ("ok", "meaning_exact") else ["Mochi.pinned"]})
        checks = [dict(at=int(n), verdict=bad_verdict) for n in ["1", *heads]]
        invalid.append(json.dumps(dict(valid_shape, checks=checks), separators=(",", ":")).encode())
    for command in commands:
        for evidence in invalid:
            reply = raw_post(url, command, evidence=evidence)
            assert b"joined-tree statement check" in reply, reply
            assert core(store, audit=True) == before
            assert files(client / "ws/target") == workspace
    # Legacy land/resolve on a head marker also publish merges; arbitrary edits
    # cannot be certified by a receipt for the read-only joined head.
    legacy = ("head " + " ".join(heads) + "\n").encode()
    land = b"\2" + string("target") + b"\0" + string("legacy") + b"\0\0"
    resolve = b"\3\1" + string("F1") + string("target") + string("legacy") + b"\0\0"
    for command in (land, resolve):
        reply = raw_post(url, command, base=legacy)
        assert b"legacy head-based workspace" in reply, reply
        assert core(store, audit=True) == before
        assert files(client / "ws/target") == workspace


def seed(root, bad):
    store, src = root / "store", root / "src"
    store.mkdir(parents=True)
    spec = src / "spec"
    (spec / "Mochi").mkdir(parents=True)
    (spec / "lean-toolchain").write_bytes((ROOT / "spec/lean-toolchain").read_bytes())
    (spec / "lakefile.lean").write_text('import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n')
    (spec / "Mochi.lean").write_text('import Mochi.Basic\n')
    basic = 'namespace Mochi\ntheorem pinned (n : Nat) : n = n := by rfl\nend Mochi\n'
    if bad in ("meaning", "parent"):
        basic = basic.replace('namespace Mochi\n', 'namespace Mochi\ndef hidden : Nat := 0\n')
    if bad == "meaning":
        basic = basic.replace('theorem pinned (n : Nat) : n = n', 'theorem pinned : hidden = hidden')
    (spec / "Mochi/Basic.lean").write_text(basic)
    baseline = root / "baseline"
    shutil.copytree(spec, baseline)
    call([M, "init"], store)
    call([M, "snapshot", "--agent", "seed", src], store)
    for name in ("left", "right"):
        branch = root / name
        shutil.copytree(src, branch)
        (branch / (name + ".txt")).write_text(name + "\n")
        if name == "left" and bad == "parent":
            (branch / "spec/Mochi/Basic.lean").write_text(
                basic.replace('end Mochi', 'theorem branchPin : hidden = hidden := by rfl\nend Mochi'))
        if name == "right":
            (branch / "spec/Mochi/Basic.lean").write_text(
                basic.replace('hidden : Nat := 0', 'hidden : Nat := 1') if bad in ("meaning", "parent")
                else basic.replace("Nat", "Bool") if bad else basic + "-- an unchanged statement\n")
        result = call([M, "snapshot", "--on", "1", "--agent", name, branch], store)
        number = re.search(r"change (\d+) submitted", result.stdout).group(1)
        call([M, "merge", number], store)
    # Construct intentional bad parents before turning on the repository's pin
    # policy. Seed through public commands, never by editing store metadata.
    call([M, "workspace", "new", "policy", "--base", "2"], store)
    (store / "ws/policy/spec/pinned").write_text("# all written theorems are pinned\n")
    call([M, "land", "--intent", "enable the pin policy", "policy"], store, codes=(0, 3))
    client = root / "client"
    client.mkdir()
    return store, client, baseline


def test_case(root, mapped, bad):
    store, client, baseline = seed(root, bad)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    with (root / "daemon.log").open("w") as log:
        daemon = subprocess.Popen([str(D), "serve", "--port", str(port),
                                   "--footprint" if mapped else "--no-mapped"], cwd=store,
                                  env=ENV, stdout=log, stderr=subprocess.STDOUT)
        try:
            for _ in range(200):
                assert daemon.poll() is None, (root / "daemon.log").read_text()[-3000:]
                if "ready on" in (root / "daemon.log").read_text():
                    break
                time.sleep(.05)
            else:
                raise AssertionError("private daemon never became ready")
            with urllib.request.urlopen(url + "/api/checked-merge") as response:
                assert response.read() == b"mochi checked merge 2\n"
            call([M, "workspace", "new", "target", "--base", "1", "--remote", url], client)
            call([M, "workspace", "status", "target", "--json", "--remote", url], client,
                 env=dict(ENV, MOCHI_REFRESH_MODE_STATUS="1"))
            call([M, "workspace", "new", "raw-view", "--base", "head", "--view", "--remote", url], client)
            heads = (client / "ws/raw-view/.mochi/base").read_text().split()[1:]
            raw_matrix(url, store, client, heads)
            before, workspace = core(store, audit=True), files(client / "ws/target")
            for evidence in ({}, {"MOCHI_CHECKED_HEAD": ",".join(heads)}):
                for command in (["refresh", "target"], ["workspace", "new", "denied", "--base", "head"],
                                ["claim", "F1", "--workspace", "target"],
                                ["release", "F1", "--workspace", "target"]):
                    refused = call([M, *command, "--remote", url], client, env=dict(ENV, **evidence), codes=(1,))
                    assert "joined-tree statement check" in refused.stdout + refused.stderr, refused
                    assert core(store, audit=True) == before
                    assert files(client / "ws/target") == workspace
                    assert not (client / "ws/denied").exists()
            before, workspace = core(store), files(client / "ws/target")
            result = call([sys.executable, DRIVER, baseline, "target", "--remote", url,
                           "--baseline-change", "1", "--out", root / "check.json"], client, codes=(4,) if bad else (0,))
            assert (root / "check.json").exists(), (result.stdout, result.stderr)
            verdict = json.loads((root / "check.json").read_text())
            if bad:
                if bad in ("meaning", "parent"):
                    assert verdict["statements_changed"] == [], verdict
                    assert verdict["meaning_changed"] == ["Mochi.branchPin" if bad == "parent" else "Mochi.pinned"], verdict
                else:
                    assert verdict["statements_changed"] == ["Mochi.pinned"], verdict
                assert "no publisher sent" in result.stderr
                assert core(store) == before, "failing joined tree published a merge"
                assert files(client / "ws/target") == workspace, "failed preflight touched target"
            else:
                assert verdict["ok"] is True and verdict["statements_changed"] == []
                assert "landed" in result.stdout, result.stdout
                assert core(store) != before, "clean merged tree was never published"
                # A checked head captured before another landing must refuse.
                call([M, "workspace", "new", "probe", "--base", "head", "--view", "--remote", url], client)
                heads = (client / "ws/probe/.mochi/base").read_text().split()[1:]
                call([M, "workspace", "new", "advance", "--base", "head", "--remote", url], client)
                (client / "ws/advance/new.txt").write_text("main moved\n")
                call([M, "land", "--intent", "race the checked frontier", "advance", "--remote", url], client, codes=(0, 3))
                # Refresh's existing mode preflight runs a read-only status and
                # primes .mochi/status-tip. Prime it before the refusal snapshot,
                # so this assertion also checks all workspace metadata exactly.
                call([M, "workspace", "status", "target", "--json", "--remote", url], client,
                     env=dict(ENV, MOCHI_REFRESH_MODE_STATUS="1"))
                before, workspace = core(store, audit=True), files(client / "ws/target")
                stale = call([M, "refresh", "target", "--remote", url], client,
                             env=dict(ENV, MOCHI_CHECKED_HEAD=",".join(heads)), codes=(1,))
                assert "main moved since" in stale.stdout + stale.stderr
                assert core(store, audit=True) == before
                after = files(client / "ws/target")
                assert after == workspace, {p: (workspace.get(p), after.get(p)) for p in workspace.keys() | after.keys() if workspace.get(p) != after.get(p)}
                # Malformed and duplicate witnesses are refused before planning.
                for value in ("oops", "1&mochi-checked-head=2"):
                    invalid = call([M, "workspace", "new", "rejected", "--base", "1", "--remote", url], client,
                                   env=dict(ENV, MOCHI_CHECKED_HEAD=value), codes=(1,))
                    assert "head witness" in invalid.stdout + invalid.stderr
                    assert not (client / "ws/rejected").exists()
                    assert core(store, audit=True) == before
                    after = files(client / "ws/target")
                    assert after == workspace, {p: (workspace.get(p), after.get(p)) for p in workspace.keys() | after.keys() if workspace.get(p) != after.get(p)}
            print(f"PASS: {'mapped' if mapped else 'loaded'} {bad or 'clean'}; raw/receipt matrix and kernel check", flush=True)
        finally:
            daemon.terminate()
            daemon.wait(timeout=30)


def local_case(root, mapped, bad):
    store, _, baseline = seed(root, bad)
    before_view = core(store)
    helper = ROOT / "tools/site/mochid/head-view.py"
    # Deployment must refuse an uncertified fork rather than stamp a merged
    # view with its largest parent ID. The raw read-only view remains available
    # to the independent checker and still cannot publish anything.
    denied = call([sys.executable, helper, M, "deploy-denied", "--statements", root / "absent-verdicts"],
                  store, codes=(4,))
    assert "no green numbered revision" in denied.stderr
    assert not (store / "ws/deploy-denied").exists()
    assert core(store) == before_view
    flag = "--mapped" if mapped else "--no-mapped"
    call([M, "workspace", "new", "checked-view", "--base", "head", "--view", flag], store)
    heads = (store / "ws/checked-view/.mochi/base").read_text().split()
    assert heads[0] == "view" and len(heads) > 2
    assert core(store) == before_view, "checker view published an implicit merge"
    verdicts = root / "green-verdicts.json"
    verdicts.write_text(json.dumps([dict(schema=2, at=1, heads=[1], checked_at=1,
                                       ok=True, context="a" * 64)]))
    # The deploy also gates on a regression-suite verdict (C31-R-suite-per-head); this
    # case is about the refresh, so give every revision a passing one.
    suite = root / "suite.json"
    suite.write_text(json.dumps([dict(schema=1, at=n, ok=True, exit=0, failed=[])
                                 for n in range(1, 64)]))
    selected = call([sys.executable, helper, M, "deploy-numbered", "--statements", verdicts,
                     "--suite", suite], store)
    assert selected.stdout == "1\n"
    assert (store / "ws/deploy-numbered/.mochi/base").read_text().strip() == "1"
    assert core(store) == before_view, "numbered deployment checkout published a merge"
    call([M, "workspace", "new", "target", "--base", "1", flag], store)
    call([M, "workspace", "status", "target", "--json", flag], store,
         env=dict(ENV, MOCHI_REFRESH_MODE_STATUS="1"))
    before, workspace = core(store, audit=True), files(store / "ws/target")
    extra = root / "extra"
    if not bad:
        shutil.copytree(store, extra)
    for command in (["refresh", "target"], ["workspace", "new", "denied", "--base", "head"],
                    ["claim", "F1", "--workspace", "target"], ["release", "F1", "--workspace", "target"],
                    ["merge-heads"], ["merge", "1"], ["snapshot", root / "src"]):
        refused = call([M, *command, flag], store, codes=(1,))
        assert "statement gate" in refused.stdout + refused.stderr or "statement check" in refused.stdout + refused.stderr, refused
        assert core(store, audit=True) == before
        assert files(store / "ws/target") == workspace
        assert not (store / "ws/denied").exists()
    env = dict(ENV, MOCHI_MAPPED="1" if mapped else "0", MOCHI_FOOTPRINT="1" if mapped else "0")
    result = call([sys.executable, DRIVER, baseline, "target", "--local", "--baseline-change", "1",
                   "--out", root / "local-check.json"], store, env=env, codes=(4,) if bad else (0,))
    if bad:
        assert "no publisher sent" in result.stderr
        assert core(store) == {k: v for k, v in before.items() if k != "events.jsonl"}
        assert files(store / "ws/target") == workspace
    else:
        assert "landed" in result.stdout
        assert core(store) != {k: v for k, v in before.items() if k != "events.jsonl"}
        command = "merge-heads" if mapped else "new"
        call([sys.executable, DRIVER, baseline, "checked-new", "--local", "--baseline-change", "1",
              "--command", command, "--out", root / "extra-check.json"], extra, env=env)
        assert core(extra) != {k: v for k, v in before.items() if k != "events.jsonl"}
    print(f"PASS: local {'mapped' if mapped else 'loaded'} {bad or 'clean'}; all raw publishers guarded", flush=True)


def inetd_case(root):
    store, client, baseline = seed(root, False)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    with (root / "inetd.log").open("w") as log:
        daemon = subprocess.Popen([sys.executable, str(ROOT / "tools/remote/inetd.py"), str(D), str(store), str(port)],
                                  env=ENV, stdout=log, stderr=subprocess.STDOUT)
        try:
            for _ in range(200):
                assert daemon.poll() is None
                if "ready" in (root / "inetd.log").read_text():
                    break
                time.sleep(.05)
            call([M, "workspace", "new", "target", "--base", "1", "--remote", url], client)
            call([M, "workspace", "new", "view", "--base", "head", "--view", "--remote", url], client)
            heads = (client / "ws/view/.mochi/base").read_text().split()[1:]
            raw_matrix(url, store, client, heads)
            call([sys.executable, DRIVER, baseline, "target", "--remote", url, "--baseline-change", "1",
                  "--command", "new", "--out", root / "inetd-check.json"], client, codes=(1,))
            # Existing target makes checkout fail: even a valid receipt must
            # retain the old refusal/no-merge contract.
            call([sys.executable, DRIVER, baseline, "new-head", "--remote", url, "--baseline-change", "1",
                  "--command", "new", "--out", root / "inetd-good.json"], client)
            print("PASS: inetd raw protocol matrix and checked head checkout", flush=True)
        finally:
            daemon.terminate()
            daemon.wait(timeout=30)


def main():
    with tempfile.TemporaryDirectory(prefix="mochi-checked-refresh-") as tmp:
        support = Path(tmp) / "support"
        support.mkdir()
        legacy = support / "old-mochi"
        legacy.write_text('#!/bin/sh\necho old-client\n')
        legacy.chmod(0o755)
        old = call([sys.executable, DRIVER, support, "unused", "--remote", "http://127.0.0.1:1",
                    "--mochi", legacy, "--out", support / "out.json"], support, codes=(4,))
        assert "client does not support mandatory checked merges" in old.stderr

        class OldServer(BaseHTTPRequestHandler):
            posts = 0

            def do_GET(self):
                self.send_response(200)
                self.end_headers()
                self.wfile.write(b"old server\n")

            def do_POST(self):
                type(self).posts += 1
                self.send_error(500)

            def log_message(self, *_args):
                pass

        server = HTTPServer(("127.0.0.1", 0), OldServer)
        thread = threading.Thread(target=server.serve_forever)
        thread.start()
        try:
            old = call([sys.executable, DRIVER, support, "unused", "--remote",
                        f"http://127.0.0.1:{server.server_port}", "--out", support / "out.json"],
                       support, codes=(4,))
            assert "server does not support mandatory checked merges" in old.stderr
            assert not (support / ".worker").exists(), "unsupported peer reached checkout"
            refused = call([M, "refresh", "absent", "--remote", f"http://127.0.0.1:{server.server_port}/"],
                           support, codes=(1,))
            assert "cannot enforce the joined-tree" in refused.stdout + refused.stderr
            assert OldServer.posts == 0, "new raw client sent a publisher to an old server"
        finally:
            server.shutdown()
            thread.join()
            server.server_close()
        print("PASS: unsupported client/server refused before any checkout", flush=True)
        for mapped in (False, True):
            for bad in (True, False, "meaning", "parent"):
                test_case(Path(tmp) / f"{mapped}-{bad}", mapped, bad)
            for bad in (True, False):
                local_case(Path(tmp) / f"local-{mapped}-{bad}", mapped, bad)
        inetd_case(Path(tmp) / "inetd")
    print("PASS: checked-refresh private-daemon matrix; all refused writes leave core/target unchanged")


if __name__ == "__main__":
    main()
