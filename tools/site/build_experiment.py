#!/usr/bin/env python3
"""Build the experiment progress page from run directories (no model calls).

usage: build_experiment.py RUNS_DIR OUT_HTML
A run directory holds run.json (arm, agents, taskset, rep, status) if the harness
wrote one, and events.jsonl (append-only, one JSON object per line with ts/event).
"""
import json, sys, pathlib, html, datetime, collections

runs_dir, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
rows = []
for rd in sorted(runs_dir.glob("*")) if runs_dir.exists() else []:
    if not rd.is_dir(): continue
    meta = {}
    for name in ("run.json", "meta.json"):
        p = rd / name
        if p.exists():
            try: meta = json.loads(p.read_text())
            except Exception: pass
    counts, last = collections.Counter(), None
    for ev in rd.rglob("events.jsonl"):
        for line in ev.read_text(errors="ignore").splitlines():
            try: e = json.loads(line)
            except Exception: continue
            counts[e.get("event", "?")] += 1
            if e.get("event") == "flag": counts["flag:" + str(e.get("flag"))] += 1
            last = max(last or 0, int(e.get("ts", 0)))
    rows.append((rd.name, meta, counts, last))

def ts(ms):
    return datetime.datetime.fromtimestamp(ms / 1000).strftime("%Y-%m-%d %H:%M") if ms else "—"

now = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
body = []
if not rows:
    body.append("<p class=empty>No runs yet. Blocked on: C13-Q1 (captured reads wired into <code>mochi land</code>), the local Qwen model server and open-source agent harness on this box (not set up yet), and adapting the run harness to it. Pilot when unblocked: one CooperBench task set, 3 agents, arms A and C, two repetitions.</p>")
else:
    by_arm = collections.Counter(m.get("arm", "?") for _, m, _, _ in rows)
    body.append("<p>" + " · ".join(f"arm {html.escape(str(a))}: {n} runs" for a, n in sorted(by_arm.items())) + "</p>")
    body.append("<table><tr><th>run</th><th>arm</th><th>agents</th><th>task set</th><th>status</th><th>lands</th><th>conflicts</th><th>stale flags</th><th>resolves</th><th>last event</th></tr>")
    for name, m, c, last in rows:
        stale = c.get("flag:stale", 0)
        body.append("<tr>" + "".join(f"<td>{html.escape(str(x))}</td>" for x in [
            name, m.get("arm", "?"), m.get("agents", "?"), m.get("taskset", "?"), m.get("status", "running" if last else "prepared"),
            c.get("land", 0), c.get("conflict", 0), stale, c.get("resolve", 0), ts(last)]) + "</tr>")
    body.append("</table>")

out.write_text(f"""<!doctype html><html><head><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>Mochi experiment</title><style>
:root{{--bg:#fbfaf7;--fg:#222;--mut:#777;--line:#ddd}}
@media (prefers-color-scheme:dark){{:root{{--bg:#16161a;--fg:#e6e6e6;--mut:#999;--line:#333}}}}
body{{background:var(--bg);color:var(--fg);font:14px/1.45 -apple-system,system-ui,sans-serif;margin:0;padding:16px;max-width:1100px}}
a{{color:inherit}} table{{border-collapse:collapse;width:100%;font-size:13px}} th,td{{border-bottom:1px solid var(--line);padding:4px 8px;text-align:left}}
th{{color:var(--mut);font-weight:600}} .empty,.mut{{color:var(--mut)}} nav a{{margin-right:14px}}
</style></head><body>
<nav><img src="/logo.svg" alt="" style="height:28px;vertical-align:middle;margin-right:8px"><a href="/">forge (mochi, dogfooded)</a><a href="/experiment.html"><b>experiment</b></a><a href="/fleet.html">fleet dashboard</a><a href="https://github.com/BasisResearch/mochi">github</a></nav>
<h2>Mochi vs git: parallel agent experiment</h2>
<p class=mut>Hypotheses, arms and analysis are preregistered in docs/experiment-plan.md and tools/experiment/PREREG.md. Counts come from each run's events.jsonl, with no model calls. Updated {now}.</p>
{''.join(body)}
</body></html>""")
print("wrote", out, len(rows), "runs")
