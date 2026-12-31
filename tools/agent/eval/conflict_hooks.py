#!/usr/bin/env python3
"""Exercise OpenCode coordination and ownership notices for imported open groups."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parents[1]
MOCHI = TOOLS.parents[1] / "spec/.lake/build/bin/mochi"


def experiment(root):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(TOOLS.parent / "experiment"))
    import prepare_run
    import runtools

    model = "zai-coding-plan/glm-5.4"
    run = dict(arm="C", tools={"mochi": str(MOCHI)}, opencode_run_model=model)
    args = ["run", "--format", "json", "--model", model, "prompt"]
    prepare_run.install_coordination(root)
    fake = root / "opencode"
    fake.write_text("""#!/usr/bin/env python3
import json, os, sys
print(json.dumps([sys.argv[1:], os.environ["MOCHI_COORD_BIN"],
                  json.loads(os.environ["OPENCODE_CONFIG_CONTENT"])["plugin"]]))
""")
    fake.chmod(0o755)
    env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", OPENCODE_CONFIG_CONTENT="{}")
    cmd = runtools.opencode_argv(root, run, "prompt")
    out = json.loads(subprocess.check_output(cmd, env=env))
    assert out == [args, str(MOCHI), [(root / "bin/agent-tools/opencode/mochi.js").as_uri()]], out
    assert "claim" in prepare_run.vcs_prompt(run)
    del run["opencode_run_model"]
    assert runtools.opencode_argv(root, run, "prompt")[-3:] == ["--auto", "--prompt", "prompt"]


def ownership(root):
    sys.path.insert(0, str(TOOLS))
    import mochi_hook as hook
    from unittest.mock import patch

    ws = root / "b"
    (ws / ".mochi").mkdir(parents=True)
    local = ws / "edits"
    local.write_text("local")
    claim = dict(status="claimed", ids=["F1", "L3"], owner="b")
    other = dict(claim, status="contended", owner="a")
    resolved = dict(status="already_resolved", resolved_by=6, remaining=[],
                    reconciliation=[dict(status="uncertain")])
    with patch.object(hook, "conflict_status", side_effect=[
            claim, claim, other, dict(claim, ids=["F1", "L3", "L4"]), resolved]) as status:
        assert "Claim held for F1 L3" in hook.notice(ws, "L3", "claim", claim=True)
        status.assert_called_with(ws, "L3", True)
        assert not hook.notice(ws)
        assert "held by a" in hook.notice(ws)
        assert "resolve F1 L3 L4" in hook.notice(ws)
        msg = hook.notice(ws)
        assert "L3 already resolved by change 6" in msg and "uncertain" in msg
        assert "conflict inspect L3 --workspace b" in msg
        assert not hook.notice(ws)
    assert local.read_text() == "local"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        experiment(Path(folder).resolve())
        ownership(Path(folder).resolve())
    print("OpenCode and conflict notices passed")
