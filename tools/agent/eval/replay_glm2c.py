#!/usr/bin/env python3
"""Offline paired hook replay. No model, live store, credentials or network."""
import collections
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time


HERE = Path(__file__).resolve().parent
HOOK = HERE.parent / "mochi_hook.py"
DATA = json.loads((HERE / "glm2c.json").read_text())
LAND = dict(ok=True, workspace="a3", change=5, flags=["conflicted"])
OPEN = dict(ok=False, ids=DATA["closed"], status="contended", owner="a2s")
DONE = dict(OPEN, ok=True, status="already_resolved", resolved_by=DATA["change"],
            owner=None, remaining=[], reconciliation=[dict(status="preserved")])
TIMES = collections.defaultdict(list)


def counters(rows):
    out = collections.Counter()
    for start, end, inp, gen, cache, actions in rows:
        out.update(steps=1, step_ms=end-start, input=inp, output=gen, cache=cache, total=inp+gen+cache)
        for action, lo, hi in actions:
            out.update(tools=1, tool_ms=hi-lo, edits=int(action=="edit"), retries=int(action=="retry"))
    return dict(out)


def replay(root):
    ws = root / "ws/a3"
    (ws / ".mochi").mkdir(parents=True)
    (ws / ".mochi/base").write_text("5")
    (ws / "mine").write_text("local")
    binary = root / "mochi"
    binary.write_text("""#!/bin/sh
echo "$@" >> "$REPLAY/calls"
case "$1" in
  conflicts) echo '{"ok":true,"items":[{"open":true,"id":"F467"}]}' ;;
  conflict) cat "$REPLAY/report" ;;
  *) exit 2 ;;
esac
""")
    binary.chmod(0o755)
    env = dict(os.environ, PATH=str(root)+":"+os.environ["PATH"], REPLAY=str(root),
               MOCHI_COORD_BIN=str(binary), MOCHI_CMD="../bin")

    def hook(label, state, command="", result=None, active=True):
        (root / "report").write_text(json.dumps(state))
        ev = dict(cwd=str(ws), tool_input=dict(command=command), tool_response=json.dumps(result))
        start = time.monotonic_ns()
        p = subprocess.run(["python3", str(HOOK), "post", "--plain"], input=json.dumps(ev),
                           env=dict(env, MOCHI_COORDINATE="1" if active else "0"),
                           text=True, check=True, capture_output=True)
        if label:
            TIMES[label].append((time.monotonic_ns()-start)/1e6)
        return p.stdout.strip()

    cmd = "../bin/land 2>&1"
    for i in range(7):
        for active in (bool(i%2), not bool(i%2)):
            if not active:
                assert "resolve" in hook("legacy", OPEN, cmd, LAND, False)
                continue
            msg = hook("claim", OPEN, cmd, LAND)
            assert "held by a2s" in msg and "wait L5" in msg, msg
            assert "claim L5" in (root / "calls").read_text().splitlines()[-1]
            assert not hook("unchanged", OPEN)
            msg = hook("closure", DONE)
            assert "change 7" in msg and "Preserved" in msg
            assert not hook("idle", DONE)

    for state in ("uncertain", "missing"):
        hook(None, OPEN, cmd, LAND)
        assert "Recover" in hook(None, dict(DONE, reconciliation=[dict(status=state)]))
    for field in (dict(remaining=["L3"]), dict(ok=False), dict(reconciliation=[])):
        hook(None, OPEN, cmd, LAND)
        assert "Recover" in hook(None, dict(DONE, **field))
    mine = dict(OPEN, owner="a3", status="claimed", ok=True)
    for status in ("missing", "uncertain"):
        hook(None, mine, cmd, LAND)
        out = hook(None, dict(DONE, reconciliation=[dict(status=status)]),
                   "../bin/resolve F467 F2004 F4006 L3 L5", dict(ok=True, committed=True, change=7))
        assert status in out and "Recover" in out and "status L5" in out, out
    assert "../bin/resolve" in hook(None, mine, cmd, LAND)
    assert not hook(None, dict(mine, status="open"))
    assert "renew L5" in hook(None, dict(mine, status="open", expires_at=int(time.time())+20))
    assert "F5000" in hook(None, dict(mine, status="open", ids=DATA["closed"]+["F5000"]))
    assert "Claim before" in hook(None, dict(OPEN, owner=None, status="expired"))
    assert "unknown" in hook(None, dict(OPEN, owner=None, status="unknown"))
    assert (ws / "mine").read_text() == "local"
    assert all(c.startswith(("conflict claim L5 ", "conflict status L5 ", "conflicts --json"))
               for c in (root / "calls").read_text().splitlines())

    # Exercise actual plugin loading through the launcher environment and a non-bash edit.
    (root / "opencode").write_text('#!/bin/sh\nexec node "$@"\n')
    (root / "opencode").chmod(0o755)
    (root / "plugin.mjs").write_text("""
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const config = JSON.parse(process.env.OPENCODE_CONFIG_CONTENT)
assert.equal(config.permission.task, 'deny')
const source = readFileSync(new URL(config.plugin[0]), 'utf8')
const {MochiPlugin} = await import("data:text/javascript," + encodeURIComponent(source))
const plugin = await MochiPlugin({directory: process.cwd()})
const after = plugin["tool.execute.after"]
function report(name) {writeFileSync(process.env.REPLAY + '/report',process.env[name])}
report('HELD')
const out = {output:process.env.LAND}
await after({tool:'bash',args:{command:'../bin/land 2>&1'}},out)
assert.match(out.output,/held by a2s/)
report('DONE')
const edit = {output:'Edited.'}
await after({tool:'edit',args:{}},edit)
assert.match(edit.output,/Edited.\\nL5 already resolved by change 7/)
""")
    env.update(OPENCODE_CONFIG_CONTENT='{"permission":{"task":"deny"}}',
               HELD=json.dumps(OPEN), DONE=json.dumps(DONE), LAND=json.dumps(LAND))
    subprocess.run(["python3", str(HERE.parent / "opencode/coordinate.py"),
                    str(binary), str(root / "plugin.mjs")], cwd=ws, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp).resolve())
    print("Median ms, seven pairs, fake CLI", {k:round(statistics.median(v), 2) for k,v in TIMES.items()})
    rows = DATA["steps"]
    retry = [r for r in rows if any(a=="retry" for a,_,_ in r[-1])]
    costly = {"fresh", "read", "diff", "edit", "retry", "diagnose"}
    candidates = [r for r in rows if r[-1] and all(a in costly for a,_,_ in r[-1])]
    print("Retry only", counters(retry))
    print("Candidate duplicate steps", counters(candidates))
    print("After closure, whole candidate steps only", counters([r for r in candidates if r[0]>=DATA["won"]]))
    print("Edits starting after closure", sum(a=="edit" and t>=DATA["won"] for r in rows for a,t,_ in r[-1]))
    print("First post-closure tool finish lag (ms)", min(t-DATA["won"] for r in rows for _,_,t in r[-1] if t>=DATA["won"]))
    print("Replay policy if contended and preserved: skip candidate steps, retain verification")
    print("Retained observed work", counters([r for r in rows if r not in candidates]))
