#!/usr/bin/env python3
"""Compare hook latency and notices on paired, private three-workspace races."""
from collections import defaultdict
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

TOOLS = Path(__file__).resolve().parents[1]
MOCHI = TOOLS.parents[1] / "spec/.lake/build/bin/mochi"
times = defaultdict(list)


def experiment(root):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(TOOLS.parent / "experiment"))
    import prepare_run
    import runtools

    model = "zai-coding-plan/glm-5.4"
    run = dict(arm="C", tools={"mochi": str(MOCHI)}, opencode_run_model=model)
    assert prepare_run.coordinated_client(run, "opencode", run["tools"], None)
    assert not prepare_run.coordinated_client(run, "opencode", run["tools"], False)
    assert not prepare_run.coordinated_client(run, "opencode", {"mochi": "/usr/bin/false"}, None)
    assert not prepare_run.coordinated_client(run, "claude", run["tools"], None)
    args = ["run", "--format", "json", "--model", model, "prompt"]
    assert runtools.opencode_argv(root, run, "prompt") == ["opencode", *args]
    run["coordinate"] = True
    prepare_run.install_coordination(root)
    fake = root / "opencode"
    fake.write_text("""#!/usr/bin/env python3
import json, os, sys
print(json.dumps([sys.argv[1:], os.environ["MOCHI_COORDINATE"],
                  json.loads(os.environ["OPENCODE_CONFIG_CONTENT"])["plugin"]]))
""")
    fake.chmod(0o755)
    env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", OPENCODE_CONFIG_CONTENT="{}")
    env.pop("MOCHI_COORDINATE", None)
    cmd = runtools.opencode_argv(root, run, "prompt")
    out = json.loads(subprocess.check_output(cmd, env=env))
    assert out == [args, "1", [(root / "bin/agent-tools/opencode/mochi.js").as_uri()]], out
    assert "claim" in prepare_run.vcs_prompt(run)
    del run["opencode_run_model"]
    assert runtools.opencode_argv(root, run, "prompt")[-3:] == ["--auto", "--prompt", "prompt"]


def trial(root, active):
    mode = "coordinated" if active else "legacy"
    env = dict(os.environ, PATH=f"{MOCHI.parent}:{os.environ['PATH']}",
               MOCHI_COORDINATE=str(int(active)), MOCHI_COORD_BIN=str(MOCHI))
    env.pop("MOCHI_CMD", None)
    env.pop("MOCHI_REMOTE", None)

    def run(*args):
        p = subprocess.run([str(MOCHI), *args], capture_output=True, text=True, cwd=root, env=env)
        assert p.returncode == 0 or (args[0] == "land" and p.returncode == 3), p
        return p.stdout

    def hook(w, label, command="", result=None):
        ws = root / "ws" / w
        ev = dict(cwd=str(ws), tool_input=dict(command=command), tool_response=result)
        start = time.perf_counter_ns()
        out = subprocess.check_output([sys.executable, str(TOOLS / "mochi_hook.py"), "post", "--plain"],
                                      input=json.dumps(ev), text=True, cwd=ws, env=env)
        times[mode + " " + label].append((time.perf_counter_ns() - start) / 1e6)
        return out.strip()

    (root / "src").mkdir()
    (root / "src/f").write_text("header\n")
    run("init")
    run("snapshot", "src")
    for w in ("a", "b", "c"):
        run("workspace", "new", w, "--base", "1")
        (root / "ws" / w / "f").write_text(f"header\n{w}\n")
    run("land", "a")
    owner = hook("b", "first", "mochi land b --json", run("land", "b", "--json"))
    peer = hook("c", "second", "../bin/land 2>&1", run("land", "c", "--json"))
    if active:
        assert "Claim held for F1 L3" in owner, owner
        assert "L4 held by b" in peer, peer
        assert "resolve F1 L3 L4" in hook("b", "expanded", "ls")
        assert not hook("b", "unchanged", "ls")
    else:
        assert "mochi resolve" in owner and "mochi resolve" in peer, (owner, peer)
    local = root / "ws/c/f"
    local.write_text("local edits\n")
    run("refresh", "b")
    (root / "ws/b/f").write_text("header\na\nb\nc\n")
    result = run("resolve", "F1", "L3", "L4", "--workspace", "b", "--json")
    winner = hook("b", "winner", "../bin/resolve F1 L3 L4", result)
    if active:
        assert "L3 already resolved by change 6" in winner and "uncertain" in winner, winner
        assert not hook("b", "winner after closure")
    else:
        assert not winner
    message = hook("c", "closure")
    if active:
        assert "L4 already resolved by change 6" in message and "uncertain" in message, message
        assert "conflict inspect L4 --workspace c" in message, message
        assert not hook("c", "after closure")
    else:
        assert not message
    assert local.read_text() == "local edits\n"


if __name__ == "__main__":
    pairs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    assert pairs > 0
    with tempfile.TemporaryDirectory() as folder:
        experiment(Path(folder).resolve())
    for i in range(pairs):
        for enabled in (bool(i % 2), not bool(i % 2)):
            with tempfile.TemporaryDirectory() as folder:
                trial(Path(folder).resolve(), enabled)
    print("Hook median ms", {k: round(statistics.median(v), 2) for k, v in times.items()})
