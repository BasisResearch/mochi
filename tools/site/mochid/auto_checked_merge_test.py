#!/usr/bin/env python3
"""Real LeanFacts and private HTTP daemons: green/red joins and landing races."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from checked_refresh_test import M, D, LF, ENV, call, core
sys.path.insert(0, str(Path(__file__).resolve().parent))
from auto_checked_merge import frontier, select_baseline
from checked_merge import numbered_green, numbered_verdicts


def installation(root):
    """Exercise the actual installer with private paths and service/owner doubles."""
    source, commands, binary = root / "src", root / "commands", root / "bin"
    source.mkdir(parents=True)
    commands.mkdir()
    binary.mkdir()
    units = root / "units"
    units.mkdir()
    working = root / "state"
    d = ROOT / "tools/site/mochid"
    for name in ("checked_merge.py", "checked_refresh.py"):
        dest = source / "tools" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / "tools" / name, dest)
    for name in ("auto_checked_merge.py", "mochi-auto-merge", "mochi-auto-merge.service", "mochi-auto-merge.timer"):
        dest = source / "tools/site/mochid" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(d / name, dest)
    (binary / "leanfacts").write_text("#!/bin/sh\nexit 0\n")
    (binary / "leanfacts").chmod(0o755)
    installer = root / "install.sh"
    installer.write_text((d / "install-auto-merge.sh").read_text().replace("/etc/systemd/system/", str(units) + "/"))
    (commands / "id").write_text("#!/bin/sh\nexit 0\n")
    (commands / "systemctl").write_text("#!" + sys.executable + "\nimport os,pathlib,sys\n"
                                        "with pathlib.Path(os.environ['AUTO_INSTALL_CALLS']).open('a') as out: out.write(' '.join(sys.argv[1:])+'\\n')\n")
    (commands / "install").write_text("#!" + sys.executable + "\nimport os,subprocess,sys\n"
                                      "args=sys.argv[1:]; keep=[]; i=0\n"
                                      "while i<len(args):\n"
                                      " if args[i] in ('-o','-g'): i+=2\n"
                                      " else: keep.append(args[i]); i+=1\n"
                                      "if any(x.endswith('checked_merge.py.new') for x in keep) and os.environ.get('AUTO_INSTALL_STALE'): sys.exit(0)\n"
                                      "sys.exit(subprocess.call([os.environ['AUTO_REAL_INSTALL'],*keep]))\n")
    for p in commands.iterdir():
        p.chmod(0o755)
    calls = root / "service-calls"
    env = dict(ENV, PATH=str(commands) + os.pathsep + os.environ["PATH"], SRC=str(source),
               MOCHI_BIN_DIR=str(binary), MOCHI_MERGE_WORK=str(working),
               AUTO_INSTALL_CALLS=str(calls), AUTO_REAL_INSTALL=shutil.which("install"))
    call(["sh", installer], root, env=env)
    for name in ("checked_merge.py", "checked_refresh.py"):
        assert (binary / name).read_bytes() == (ROOT / "tools" / name).read_bytes()
    for name in ("auto_checked_merge.py", "mochi-auto-merge"):
        assert (binary / name).read_bytes() == (d / name).read_bytes()
    assert calls.read_text().splitlines() == ["daemon-reload", "enable --now mochi-auto-merge.timer"]
    assert working.stat().st_mode & 0o777 == 0o700
    assert "Slice=fleet.slice" in (units / "mochi-auto-merge.service").read_text()
    assert "TimeoutStartSec=30min" in (units / "mochi-auto-merge.service").read_text()
    calls.unlink()
    (binary / "checked_merge.py.new").write_text("stale script")
    call(["sh", installer], root, env=dict(env, AUTO_INSTALL_STALE="1"), codes=(1,))
    assert not calls.exists(), "stale helper enabled a timer"
    print("PASS: auto-merge installer exact scripts, bounded fleet unit, stale-helper refusal", flush=True)


def fixture(root, bad=False, regress_bad=False, joined_bad=False, extra_reference=False):
    store, src = root / "store", root / "src"
    store.mkdir(parents=True)
    spec = src / "spec"
    (spec / "Mochi").mkdir(parents=True)
    (spec / "lean-toolchain").write_bytes((ROOT / "spec/lean-toolchain").read_bytes())
    (spec / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n")
    (spec / "Mochi.lean").write_text("import Mochi.Basic\n")
    basic = "namespace Mochi\ntheorem pinned (n : Nat) : n = n := by rfl\nend Mochi\n"
    if joined_bad:
        basic = basic.replace("namespace Mochi\n", "namespace Mochi\ndef hidden : Nat := 0\n")
    (spec / "Mochi/Basic.lean").write_text(basic)
    gate = src / "tools/fuzz/regress/run_all.sh"
    gate.parent.mkdir(parents=True)
    # A real, deliberately tiny regression suite for this tiny repository.
    # It verifies the actual joined candidate, not either individual parent.
    gate.write_text("#!/bin/sh\nset -eu\ntest -f left.txt\ntest -f right.txt\n"
                    "test -f spec/pinned\nif test -f reject-regress; then exit 1; fi\n"
                    "if [ -n \"${AUTO_TEST_RED_FILE:-}\" ]; then\n"
                    "python3 - <<'PY'\nimport json,os,pathlib\n"
                    "p=pathlib.Path(os.environ['AUTO_TEST_RED_FILE']); rows=json.loads(p.read_text())\n"
                    "rows.append(dict(rows[-1],ok=False,exit=3)); p.write_text(json.dumps(rows))\nPY\nfi\n"
                    "echo 'fixture joined regressions: PASS'\n")
    if regress_bad:
        (src / "reject-regress").touch()
    call([M, "init"], store)
    call([M, "snapshot", "--agent", "seed", src], store)
    for n, name in ((2, "left"), (3, "right")):
        branch = root / name
        shutil.copytree(src, branch)
        (branch / (name + ".txt")).write_text(name + "\n")
        if bad and name == "right":
            (branch / "spec/Mochi/Basic.lean").write_text(basic.replace("Nat", "Bool"))
        if joined_bad:
            # Each branch preserves the baseline. Together, the right branch's
            # definition change alters the meaning of the left's new theorem.
            value = (basic.replace("end Mochi", "theorem branchPin : hidden = hidden := by rfl\nend Mochi")
                     if name == "left" else basic.replace("hidden : Nat := 0", "hidden : Nat := 1"))
            (branch / "spec/Mochi/Basic.lean").write_text(value)
        if extra_reference and name == "left":
            (branch / "spec/Mochi/Basic.lean").write_text(
                basic.replace("end Mochi", "theorem savedLater : True := by trivial\nend Mochi"))
        call([M, "snapshot", "--on", "1", "--agent", name, branch], store)
        call([M, "merge", str(n)], store)
    call([M, "workspace", "new", "policy", "--base", "2"], store)
    (store / "ws/policy/spec/pinned").write_text("# all written statements remain pinned\n")
    call([M, "land", "--intent", "enable the pin policy", "policy"], store, codes=(0, 3))
    # Produce the simulated box's initial trusted baseline with the real kernel
    # comparator. Subsequent per-head verdicts are produced only by the worker.
    call(["nice", "lake", "build", "Mochi", "Mochi.Basic"], spec)
    nodes = root / "baseline.nodes"
    call([LF, "tree-nodes", spec, "Mochi", nodes], root)
    pinned = root / "pinned"
    pinned.write_text("")
    v = json.loads(call([LF, "tree-check", nodes, nodes, pinned], root).stdout)
    assert v["ok"] is True and v["meaning_exact"] is True
    row = dict(v, schema=2, at=1, heads=[1], checked_at=1, exit=0,
               context=hashlib.sha256(b"[1]").hexdigest())
    public = root / "mochi.json"
    public.write_text(json.dumps([row]))
    return store, public


RACE_CLIENT = r'''#!/usr/bin/env python3
import hashlib,json,os,pathlib,subprocess,sys
env=dict(os.environ); real=env['AUTO_TEST_REAL']; args=sys.argv[1:]
publish=args[:2]==['workspace','new'] and args[2].startswith('auto-join-')
view=args[:2]==['workspace','new'] and '--view' in args
race=env.get('AUTO_TEST_RACE')
trigger=(race=='publish' and publish) or (race=='view' and view)
if trigger:
    for k in ('MOCHI_CHECKED_HEAD','MOCHI_JOINED_RECEIPT'): env.pop(k,None)
    p=subprocess.run([real,'land','--intent','race the automated join','racer','--remote',env['AUTO_TEST_URL']],
                     cwd=env['AUTO_TEST_CLIENT'],env=env,capture_output=True,text=True)
    assert p.returncode == 1 and 'private proposal ' in p.stderr, p
    key=p.stderr.split('private proposal ',1)[1].split()[0]
    data=subprocess.check_output([real,'proposal','file',key,'race.txt'],cwd=env['AUTO_TEST_CLIENT'],env=env)
    assert data == b'independent concurrent landing\n'
    pathlib.Path(env['AUTO_TEST_FIRED']).write_text(key)
    store=pathlib.Path(env['AUTO_TEST_STORE'])/'.mochi'
    expected={n:hashlib.sha256((store/n).read_bytes()).hexdigest() for n in ('objects','log')}
    pathlib.Path(env['AUTO_TEST_CORE']).write_text(json.dumps(expected))
os.execve(real,[real,*args],dict(os.environ))
'''


def case(root, mode, mapped=True):
    store, public = fixture(root, bad=mode == "red", regress_bad=mode == "regress", joined_bad=mode == "joined-red",
                            extra_reference=mode == "missing-from-ancestor")
    if mode == "killed-check":
        # C31-R-statements-restart: a deploy killed the run, so the checker recorded
        # "FAILED exit 5: mochi workspace failed". That is NOT a verdict on the
        # statements, and must not make the join back off -- the 2028 deploy held it
        # for 14 minutes although both heads were green.
        rows = json.loads(public.read_text())
        rows.extend([dict(rows[0], at=3, heads=[3], checked_at=3),
                     dict(rows[0], at=3, heads=[3], checked_at=3, ok=False, exit=5,
                          error="mochi workspace failed (exit 1)")])
        public.write_text(json.dumps(rows))
    if mode in ("known-red", "orphaned-red"):
        # The per-head red verdict below is genuine: compare the real changed
        # head in the separate red case. Here exercise latest-red precedence
        # without spending another kernel run in a read-only policy test.
        rows = json.loads(public.read_text())
        rows.extend([dict(rows[0], at=3, heads=[3], checked_at=3),
                     dict(rows[0], at=3, heads=[3], checked_at=3, ok=False, exit=3)])
        public.write_text(json.dumps(rows))
    elif mode == "no-anchor":
        public.write_text("[]")
    if mode in ("orphaned-check", "orphaned-red"):
        rows = json.loads(public.read_text())
        # Real baseline green from the kernel, then an abandoned baseline check
        # and a head check whose invocation stopped. Never invent a head green.
        if mode == "orphaned-check":
            rows.append(dict(rows[0], checking=True, ok=False, checked_at=None))
        rows.append(dict(rows[0], at=3, heads=[3], checking=True, ok=False, checked_at=None))
        public.write_text(json.dumps(rows))
    green_receipt = None
    if mode in ("bootstrap", "corrupt-green", "missing-from-ancestor"):
        # The real box checker owns this pair. Preserve its exact real nodes
        # and declarations, not a fabricated green for any untested branch.
        nodes = root / "baseline.nodes"
        ref_at, ref_heads = 1, [1]
        if mode == "missing-from-ancestor":
            call([M, "workspace", "new", "reference", "--base", "head", "--view"], store)
            spec = store / "ws/reference/spec"
            call(["nice", "lake", "build", "Mochi", "Mochi.Basic"], spec)
            nodes = root / "joined-green.nodes"
            call([LF, "tree-nodes", spec, "Mochi", nodes], root)
            result = json.loads(call([LF, "tree-check", root / "baseline.nodes", nodes, spec / "pinned"], root).stdout)
            assert result["ok"] and result["theorems_added"] == ["Mochi.savedLater"]
            ref_at, ref_heads = 4, [3, 4]
        green_receipt = root / "green.json"
        green_receipt.write_text(json.dumps(dict(schema=2, at=ref_at, heads=ref_heads, context="a" * 64,
                                                 nodes=nodes.name,
                                                 nodes_sha256=hashlib.sha256(nodes.read_bytes()).hexdigest(),
                                                 decls_sha256=hashlib.sha256(Path(str(nodes) + ".decls").read_bytes()).hexdigest())))
        public.write_text("[]")
        if mode == "corrupt-green":
            nodes.write_bytes(nodes.read_bytes() + b"corrupt")
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    env = dict(ENV, LEAN_NUM_THREADS="6", PYTHONDONTWRITEBYTECODE="1",
               MOCHI_CHECKER_ROOT=str(ROOT), MOCHI_PUBLICATION_TIMEOUT_MS="60000",
               MOCHI_PUBLICATION_CHECKER=str(ROOT / "tools/publication_check.py"))
    with (root / "daemon.log").open("w") as log:
        daemon = subprocess.Popen([str(D), "serve", "--port", str(port),
                                   "--footprint" if mapped else "--no-mapped"], cwd=store,
                                  env=env, stdout=log, stderr=subprocess.STDOUT)
        try:
            for _ in range(400):
                assert daemon.poll() is None, (root / "daemon.log").read_text()[-3000:]
                if "ready on" in (root / "daemon.log").read_text():
                    break
                time.sleep(.025)
            else:
                raise AssertionError("private daemon never ready")
            mochi = M
            if mode in ("race-publish", "race-view"):
                client = root / "race-client"
                client.mkdir()
                call([M, "workspace", "new", "racer", "--base", "1", "--remote", url], client)
                (client / "ws/racer/race.txt").write_text("independent concurrent landing\n")
                wrapper = root / "mochi-race"
                wrapper.write_text(RACE_CLIENT)
                wrapper.chmod(0o755)
                env.update(MOCHI_PROPOSALS=str(root / "private"), AUTO_TEST_REAL=str(M), AUTO_TEST_URL=url, AUTO_TEST_CLIENT=str(client),
                           AUTO_TEST_RACE=mode.removeprefix("race-"), AUTO_TEST_FIRED=str(root / "race-fired"),
                           AUTO_TEST_STORE=str(store), AUTO_TEST_CORE=str(root / "race-core.json"))
                mochi = wrapper
            verdicts = root / "heads.json"
            if mode in ("orphaned-check", "orphaned-red"):
                commands = root / "commands"
                commands.mkdir()
                systemctl = commands / "systemctl"
                systemctl.write_text("#!/bin/sh\n[ \"$1\" = show ] || exit 1\necho ActiveState=inactive\n")
                systemctl.chmod(0o755)
                env["PATH"] = str(commands) + os.pathsep + env["PATH"]
            if mode == "red-during-gate":
                env["AUTO_TEST_RED_FILE"] = str(verdicts)
            command = [sys.executable, ROOT / "tools/site/mochid/auto_checked_merge.py",
                       "--remote", url, "--mochi", mochi, "--leanfacts", LF,
                       "--checker", ROOT / "tools/checked_refresh.py", "--source", root / "src",
                       "--work", root / "work", "--statements", public, "--head-verdicts", verdicts]
            if green_receipt:
                command += ["--green-receipt", green_receipt]
            before = core(store)
            result = call(command, root, env=env, codes=(0, 1, 4))
            (root / "worker.log").write_text(result.stdout + result.stderr)
            changes = json.loads(call([M, "log", "--remote", url, "--json"], root).stdout)["changes"]
            heads = frontier(changes)[0]
            if mode.startswith("race-"):
                assert (root / "race-fired").read_text().startswith("P-")
                assert before == json.loads((root / "race-core.json").read_text())
                call([M, "workspace", "new", "visible", "--base", "head", "--remote", url], root)
                assert not (root / "ws/visible/race.txt").exists()
            if mode in ("green", "bootstrap", "orphaned-check", "race-view", "race-publish"):
                assert result.returncode == 0, result.stderr[-2000:]
                assert len(heads) == 1 and heads[0] > 4, (heads, result.stdout)
                joined = [c for c in changes if c["intent"] == "merge heads"]
                assert len(joined) == 1 and sorted(joined[0]["deps"]) == [3, 4], joined
                assert all(numbered_green(r) for r in numbered_verdicts(verdicts).values())
                receipt = json.loads((root / "work/joined-check.json.receipt.json").read_text())
                assert receipt["heads"] == [3, 4] and {c["at"] for c in receipt["checks"]} == {1, 3, 4}
                after = core(store)
                stale = root / "work/attempt-stale"
                stale.mkdir()
                (stale / ".auto-checked-merge-owned").write_text(url + "\n")
                unrelated = root / "work/attempt-unmarked"
                unrelated.mkdir()
                (unrelated / "keep").write_text("not owned by the worker")
                again = call(command, root, env=env)
                assert "no join needed" in again.stdout and core(store) == after
                assert not stale.exists() and (unrelated / "keep").is_file()
                if mode == "bootstrap":
                    assert "numbered baseline 1 checked against durable box green" in result.stdout
            else:
                assert core(store) == before, "refused worker wrote a change"
                assert heads == [3, 4]
                if mode == "orphaned-red":
                    # Wording changed with C31-R-statements-restart: a genuine red is
                    # now reported as a red head, separately from an unfinished one.
                    assert result.returncode == 0 and "has a red head" in result.stdout
                if mode == "killed-check":
                    # The join must NOT call this red, and must NOT back off: it says so,
                    # and it records no attempt, so the next tick tries again at once.
                    out = result.stdout + result.stderr
                    assert result.returncode == 0, (result.returncode, out[-2000:])
                    assert "unfinished head" in result.stdout, out[-2000:]
                    assert "has a red head" not in result.stdout, out[-2000:]
                    assert "not backing off" in result.stdout, out[-2000:]
                    state = root / "work/state.json"
                    if state.exists():
                        assert "red-head" not in state.read_text(), (
                            "a killed check was recorded as a red head, which is the "
                            "back-off that held the join for 14 minutes")
                if mode == "red":
                    rows = numbered_verdicts(verdicts)
                    assert rows[3]["ok"] is False and rows[3]["statements_changed"] == ["Mochi.pinned"]
                    assert rows[4]["ok"] is True
                    assert not (root / "work/joined-check.json.receipt.json").exists()
                if mode == "regress":
                    assert result.returncode == 4
                    assert "returned non-zero" in result.stderr
                if mode == "joined-red":
                    assert result.returncode == 4 and "no publisher sent" in result.stderr, (result.returncode, result.stdout[-4000:], result.stderr[-4000:])
                    assert all(r["ok"] for r in numbered_verdicts(verdicts).values())
                    v = json.loads((root / "work/joined-check.json").read_text())
                    assert v["meaning_changed"] == ["Mochi.branchPin"]
                if mode == "red-during-gate":
                    assert result.returncode == 4 and "lacks a completed green" in result.stderr
                if mode == "corrupt-green":
                    assert result.returncode == 4 and "do not agree" in result.stderr
                if mode == "missing-from-ancestor":
                    assert result.returncode == 0 and "does not preserve the durable box green" in result.stdout
                    assert not (root / "work/numbered-baseline.json").exists(), "missing theorem silently rebaselined"
            print(f"PASS: auto-merge {'mapped' if mapped else 'loaded'} {mode}; frontier {heads}", flush=True)
        finally:
            daemon.terminate()
            daemon.wait(timeout=30)


def main():
    with tempfile.TemporaryDirectory(prefix="mochi-auto-checked-") as tmp:
        root = Path(tmp)
        installation(root / "installation")
        for mode in ("green", "orphaned-check", "orphaned-red", "red", "joined-red", "known-red", "killed-check", "no-anchor", "bootstrap", "corrupt-green",
                     "missing-from-ancestor", "regress", "red-during-gate", "race-view", "race-publish"):
            case(root / mode, mode)
        case(root / "loaded-green", "green", mapped=False)
        case(root / "loaded-race", "race-publish", mapped=False)


if __name__ == "__main__":
    main()
