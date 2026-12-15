#!/usr/bin/env python3
"""Aggregate mochifuzz traces: seeds, steps, op mix, faults, findings."""
import json, sys, glob, os, collections

ops = collections.Counter(); props = collections.Counter(); cover = collections.Counter()
seeds = 0; steps = 0; fails = []; allowed = collections.Counter(); notes = collections.Counter()
for d in sys.argv[1:]:
    for f in sorted(glob.glob(os.path.join(d, "trace-*.json"))):
        try:
            v = json.load(open(f))
        except Exception:
            continue
        seeds += 1
        steps += len(v["trace"])
        for o in v["trace"]:
            ops[o["op"]] += 1
        for k, n in (v.get("coverage") or {}).items():
            cover[k] += n
        for a in (v.get("allowed") or []):
            allowed[f"{a['prop']}: {a['detail'][:60]}"] += 1
        for n in (v.get("notes") or []):
            if "filled the store" in n: notes["disk filled to 0 B free"] += 1
            if "killed mochid" in n: notes["mochid SIGKILLed mid-land"] += 1
            if "stale .mochi/lock" in n: notes["stale .mochi/lock planted"] += 1
            if "known bug 4" in n: notes["flagged land carried sides in --json, wrote no side files"] += 1
        if not v["ok"]:
            fails.append((v["seed"], v.get("failed_at"), v.get("prop"), v.get("detail")))
            props[v.get("prop")] += 1
print(f"seeds: {seeds}   steps: {steps}")
print("op mix:", dict(sorted(ops.items(), key=lambda kv: -kv[1])))
print("fault events:", dict(notes))
print("outcomes reached:", dict(sorted(cover.items(), key=lambda kv: -kv[1])))
print("allowed (already filed):", dict(allowed))
print(f"failures: {len(fails)}")
for s, at, p, det in fails:
    print(f"  seed {s} step {at}: {p}: {str(det)[:160]}")
