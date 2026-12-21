"""Synthetic sessions exercise the postprocessor without OpenCode or a store."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def step(t, command, output="", tool="bash"):
    part = dict(tool=tool, state=dict(time=dict(start=t+1, end=t+6), input=dict(command=command), output=output))
    usage = dict(total=16, input=3, output=2, reasoning=0, cache=dict(read=10, write=1))
    return [dict(type="step_start", timestamp=t), dict(type="tool_use", part=part),
            dict(type="step_finish", timestamp=t+8, part=dict(tokens=usage))]


def write(path, records):
    path.write_text("".join(json.dumps(r)+"\n" for r in records))


def test(root):
    events, log = root/"events.jsonl", root/"worker.log"
    land = dict(ts=1, event="land", workspace="agent", change=42, flags=["conflicted"])
    close = dict(ts=19, event="resolve", workspace="peer", change=89, resolved=["F81","L42"])
    write(events, [land, close])
    cmd = [sys.executable, str(HERE/"coord_metrics.py"), "--events", str(events), "--worker", f"agent={log}"]

    def run(rows):
        write(log, rows)
        return json.loads(subprocess.check_output(cmd))["agent"]

    old = step(31, "../bin/resolve F81 2>&1", '{"ok":false,"error":"unknown conflict F81"}')
    edit = step(21, "", tool="edit")
    sample = step(5, "../bin/fresh tmp") + edit + old + step(41, "python -m pytest")
    report = run(sample)
    costs = report["by_step"]
    assert report["attempts"]["candidate_edits_after_closure"] == 1
    assert report["attempts"]["closed_retry"] == 1
    assert report["command_ms"]["resolve"]["median"] == 5
    for key in ("candidate_before_or_crossing_closure", "candidate_after_closure", "blocked_attempt", "test_or_mixed_test"):
        assert costs[key] == dict(steps=1, step_ms=8, tools=1, tool_busy_ms=5,
            total=16, input=3, output=2, cache_read=10, cache_write=1, reasoning=0)
    assert sum(group["total"] for group in costs.values()) == report["all"]["total"]
    # An OpenCode notification ends the window. A later edit could be recovery.
    report = run(step(20, "ls", "L42 already resolved by change 89. Keep edits.") + step(40, "", tool="edit"))
    assert report["attempts"]["candidate_edits_after_closure"] == 0
    # A successful idempotent response costs a call but is not a blocked attempt.
    report = run(step(30, "mochi resolve F81 --workspace agent", '{"ok":true,"status":"already_resolved"}')
                 + step(40, "mochi resolve F81", '{"ok":false,"status":"contended"}'))
    assert report["attempts"]["closed_noop"] == report["attempts"]["repeated_resolve_calls"] == 1
    assert report["attempts"]["contended_resolve"] == report["by_step"]["blocked_attempt"]["steps"] == 1
    # Ambiguous ID reuse and compound shell commands do not establish a closed retry.
    write(events, [land, close, dict(land,ts=25,change=90)])
    report = run(old + step(41, "../bin/resolve F81 && pytest"))
    assert not report["attempts"]["closed_retry"]
    assert report["attempts"]["mixed_shell_with_resolve"] == 1
    assert report["command_ms"]["resolve"]["count"] == 1
    assert report["by_step"]["test_or_mixed_test"]["steps"] == 1
    # Charge simultaneous tool spans only once.
    both = step(60, "ls")
    both.insert(1, both[1])
    assert run(both)["all"]["tool_busy_ms"] == 5
    write(log, both[:-1])
    assert subprocess.run(cmd, capture_output=True).returncode != 0


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(tmp))
    print("coordination metrics: ok")
