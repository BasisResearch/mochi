#!/usr/bin/env python3
"""Build the experiment progress page from run directories (no model calls).

usage: build_experiment.py RUNS_DIR OUT_HTML [STATUS_JSON]
A run directory holds run.json (arm, agents, taskset, rep, status) if the harness
wrote one, and events.jsonl (append-only, one JSON object per line with ts/event).
STATUS_JSON (default RUNS_DIR/../e1-status.json) is the lead's progress file:
{"steps": [{"label", "state": done|active|todo, "note"}],
 "pilot": [{"run", "arm", "rep", "taskset", "agents", "state", "note"}],
 "comparison": [the same, for the confirmatory runs; shown apart from the pilot],
 "notes": [str: known task defects and other caveats, shown above the run tables],
 "budget": {"cap_pct", "used_pct", "measured", "note"}, "updated"}.
Tokens per run come from run.json "tokens" and "usage", which tools/experiment/meter.py writes
(input / output / cache read / cache write, summed over the run's agents and resolver, and the
account's weekly usage gained during the run). Dry runs (e1-dry-*) are left out unless E1_SHOW_DRY=1.
"""
import json, os, sys, pathlib, html, datetime, collections

runs_dir, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
status_p = pathlib.Path(sys.argv[3]) if len(sys.argv) > 3 else runs_dir.parent / "e1-status.json"
try: status = json.loads(status_p.read_text())
except Exception: status = {}
E = lambda x: html.escape(str(x))
rows = []
for rd in sorted(runs_dir.glob("*")) if runs_dir.exists() else []:
    if not rd.is_dir(): continue
    if "-dry-" in rd.name and not os.environ.get("E1_SHOW_DRY"): continue   # harness dry runs (prepare_run.py --synthetic)
    meta = {}
    oc = {}
    if (rd / "outcome.json").exists():
        try: oc = json.loads((rd / "outcome.json").read_text())
        except Exception: pass
    meta = dict(meta, _outcome=oc)
    for name in ("run.json", "meta.json"):
        p = rd / name
        if p.exists():
            try: meta = dict(json.loads(p.read_text()), _outcome=oc)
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

def kt(n):
    return "—" if not n else f"{n / 1e6:.2f}M" if n >= 1e6 else f"{n / 1e3:.0f}k" if n >= 1e4 else f"{n:,}"

def tok(m):
    """The run's tokens, 'in / out / cache read / cache write', and its weekly share (meter.py)."""
    t = (m.get("tokens") or {}).get("total") or {}
    if not t:
        return "—", "—"
    s = " / ".join(kt(t.get(k, 0)) for k in ("input_tokens", "output_tokens", "cache_read_input_tokens", "cache_creation_input_tokens"))
    d = (m.get("usage") or {}).get("week_delta_pct")
    return s, ("—" if d is None else f"{d:g}%")

def ts(ms):
    return datetime.datetime.fromtimestamp(ms / 1000).strftime("%Y-%m-%d %H:%M") if ms else "—"

now = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
body = []
MARK = {"done": "&#10003;", "active": "&#9679;", "todo": "&#9675;"}
if status.get("steps"):
    body.append("<h3>Where it stands</h3><table>")
    for st in status["steps"]:
        k = st.get("state", "todo")
        body.append(f"<tr class={E(k)}><td class=mk>{MARK.get(k, '')}</td><td>{E(st.get('label', ''))}</td><td class=mut>{E(st.get('note', ''))}</td></tr>")
    body.append("</table>")
b = status.get("budget")
if b:
    cap, used = float(b.get("cap_pct", 15)), float(b.get("used_pct", 0))
    w = max(0, min(100, 100 * used / cap)) if cap else 0
    body.append(f"<h3>Budget</h3><p>{used:g}% of Kiran's weekly maximum used, out of {cap:g}% allowed. "
                f"<span class=mut>{E(b.get('note', ''))} Measured {E(b.get('measured', ''))}.</span></p>"
                f"<div class=bar><div style='width:{w:.0f}%'></div></div>")
done_runs = {name: (m, c, last) for name, m, c, last in rows}
def wtok(m):
    t = (m.get("tokens") or {}).get("total") or {}
    return (kt(t.get("all")), kt(t.get("weighted", t.get("all")))) if t else ("—", "—")

def section(title, items, blurb=""):
    """A table of planned runs (pilot or comparison) with their graded outcome (grade_run.py's outcome.json)."""
    body.append(f"<h3>{E(title)}</h3>" + (f"<p class=mut>{E(blurb)}</p>" if blurb else ""))
    body.append("<table><tr><th>run</th><th>arm</th><th>model</th><th>state</th><th>landed</th><th>passing</th>"
                "<th>handoffs</th><th>silent faults</th><th>tokens raw</th><th>weighted</th><th>note</th></tr>")
    for r in items:
        m, c, last = done_runs.get(r.get("run"), ({}, collections.Counter(), None))
        o = m.get("_outcome") or {}
        k = o.get("k") or m.get("agents") or r.get("agents")
        frac = lambda v: "—" if v is None else f"{v}/{k}" if k else str(v)
        state = r.get("state") or m.get("status") or ("running" if last else "planned")
        model = (m.get("model") or r.get("model") or "").replace("claude-", "")
        body.append("<tr>" + "".join(f"<td>{E(x)}</td>" for x in [
            r.get("run"), r.get("arm"), model, state, frac(o.get("features_landed")), frac(o.get("features_passed")),
            o.get("handoffs", "—"), o.get("silent_faults", "—"), *wtok(m)]) + f"<td class=mut>{E(r.get('note', ''))}</td></tr>")
    body.append("</table>")

if status.get("notes"):
    body.append("<h3>Notes</h3><ul>" + "".join(f"<li>{E(n)}</li>" for n in status["notes"]) + "</ul>")
if status.get("comparison"):
    section("Comparison (confirmatory)", status["comparison"],
            "Fresh on Mochi build 85 (change 84), after the PREREG amendment of 2026-12-08: runs from schedule.json in its order.")
if status.get("pilot"):
    section("Pilot (never confirmatory)", status["pilot"],
            "Every run before the 2026-12-08 evening amendment. Arm C ran Mochi builds before change 84; C-r3 hit the lost-edit bug it fixes.")
if not rows:
    body.append("<p class=empty>No runs have started yet.</p>")
else:
    body.append("<h3>All runs</h3>")
    by_arm = collections.Counter(m.get("arm", "?") for _, m, _, _ in rows)
    body.append("<p>" + " · ".join(f"arm {html.escape(str(a))}: {n} runs" for a, n in sorted(by_arm.items())) + "</p>")
    body.append("<table><tr><th>run</th><th>arm</th><th>agents</th><th>task set</th><th>status</th><th>lands</th><th>conflicts</th><th>stale flags</th><th>resolves</th><th>tokens in / out / cache r / w</th><th>week</th><th>last event</th></tr>")
    for name, m, c, last in rows:
        stale = c.get("flag:stale", 0)
        body.append("<tr>" + "".join(f"<td>{html.escape(str(x))}</td>" for x in [
            name, m.get("arm", "?"), m.get("agents", "?"), m.get("taskset", "?"), m.get("status", "running" if last else "prepared"),
            c.get("land", 0), c.get("conflict", 0), stale, c.get("resolve", 0), *tok(m), ts(last)]) + "</tr>")
    body.append("</table>")

out.write_text(f"""<!doctype html><html><head><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>Mochi experiment</title><style>
:root{{--bg:#fff;--fg:#1f2328;--mut:#656d76;--line:#d0d7de;--acc:#5BCEFA;--pink:#F5A9B8}}
body{{background:var(--bg);color:var(--fg);font:14px/1.45 -apple-system,system-ui,sans-serif;margin:0;padding:16px;max-width:1100px}}
a{{color:inherit}} table{{border-collapse:collapse;width:100%;font-size:13px}} th,td{{border-bottom:1px solid var(--line);padding:4px 8px;text-align:left}}
th{{color:var(--mut);font-weight:600}} .empty,.mut{{color:var(--mut)}} nav a{{margin-right:14px}}
h3{{margin:20px 0 6px;font-size:15px}} td.mk{{width:18px;text-align:center}} tr.done td.mk{{color:#1a7f37}} tr.active td.mk{{color:var(--acc)}} tr.todo{{color:var(--mut)}}
.bar{{height:8px;background:#eaeef2;border-radius:4px;overflow:hidden;max-width:420px}} .bar div{{height:100%;background:linear-gradient(90deg,var(--acc),var(--pink))}}
</style></head><body>
<nav><img src="/logo.svg" alt="" style="height:28px;vertical-align:middle;margin-right:8px"><a href="/">forge</a><a href="/experiment.html"><b>experiment</b></a><a href="/fleet.html">fleet dashboard</a><a href="https://github.com/BasisResearch/mochi">github</a></nav>
<h2>Mochi vs git: parallel agent experiment</h2>
<p class=mut>Does Mochi make parallel agents cheaper or safer than git? The hypotheses, arms and analysis were fixed before any run (docs/experiment-plan.md, tools/experiment/PREREG.md). Run counts come from each run's event log. Updated {now}.</p>
{''.join(body)}
</body></html>""")
print("wrote", out, len(rows), "runs")
