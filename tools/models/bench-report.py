#!/usr/bin/env python3
"""Summarise bench-opencode.sh output dirs: per-stream and aggregate token rates.
usage: bench-report.py /opt/bench/results/n1 [n3 ...]"""
import json, re, sys, statistics as st
from pathlib import Path

EVAL = re.compile(r"id\s+(\d+) \| task (\d+) \|\s+eval time =\s+([\d.]+) ms /\s+(\d+) tokens")
PROMPT = re.compile(r"id\s+(\d+) \| task (\d+) \| prompt eval time =\s+([\d.]+) ms /\s+(\d+) tokens")

def metrics(p):
    m = {}
    for line in Path(p).read_text().splitlines():
        if line and not line.startswith("#"):
            k, v = line.rsplit(" ", 1); m[k] = float(v)
    return m

def steps(p):
    """opencode step_finish events = one model call each, with token counts."""
    out = []
    for line in Path(p).read_text().splitlines():
        try: ev = json.loads(line)
        except ValueError: continue
        if ev.get("type") == "step_finish":
            out.append(ev["part"]["tokens"])
    return out

print("| N | tests pass | wall s | session s (mean / max) | calls | out tok | decode tok/s per stream (token-weighted / median / p10) | aggregate decode tok/s | prompt tok sent (oc) | prompt tok computed (server) | aggregate prefill tok/s |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for d in map(Path, sys.argv[1:]):
    n = int(d.name.lstrip("n"))
    t0, t1 = map(float, (d / "wall").read_text().split()); wall = t1 - t0
    done = [l.split() for f in sorted(d.glob("s*.done")) for l in [f.read_text()]]
    passed = sum(x[2] == "pass" for x in done)
    sess = [float(x[4]) - float(x[3]) for x in done]
    calls = out = sent = 0
    for f in d.glob("s*.jsonl"):
        for t in steps(f):
            calls += 1; out += t["output"] + t.get("reasoning", 0)
            sent += t["input"] + t["cache"]["read"]
    log = (d / "server.log").read_text()
    ev = [(float(ms), int(n_)) for _, _, ms, n_ in EVAL.findall(log) if int(n_) > 0]
    pr = [(float(ms), int(n_)) for _, _, ms, n_ in PROMPT.findall(log) if int(n_) >= 64]
    rates = sorted(n_ / (ms / 1000) for ms, n_ in ev)
    weighted = sum(n_ for _, n_ in ev) / (sum(ms for ms, _ in ev) / 1000)
    p10 = rates[int(0.1 * (len(rates) - 1))]
    a, b = metrics(d / "metrics.before"), metrics(d / "metrics.after")
    dp = b["llamacpp:tokens_predicted_total"] - a["llamacpp:tokens_predicted_total"]
    dq = b["llamacpp:prompt_tokens_total"] - a["llamacpp:prompt_tokens_total"]
    print(f"| {n} | {passed}/{n} | {wall:.0f} | {st.mean(sess):.0f} / {max(sess):.0f} | {calls} | {out} | "
          f"{weighted:.2f} / {st.median(rates):.2f} / {p10:.2f} | {dp / wall:.2f} | {sent} | {dq:.0f} | {dq / wall:.1f} |")
