#!/usr/bin/env python3
"""Build the preregistered task sets (tasksets.json) from the fetched sources.

Deterministic (seed 42); writes identifiers only (no task text, see LICENSES.md).

  W1  CooperBench: one set = k features of one task, each feature to one agent.
      k=3 from the `team3_250` subset (one triplet per task); k=5, 8 sampled the
      same way from tasks with at least k features.
  W2  STALE real-derived tier: one set = k consumer tasks (task B) on k distinct
      Django helpers, each helper broken by its scripted task A (mechanisms
      balanced round-robin), all at one Django base (W2_BASE).
  W3  Independent controls: W2's consumer tasks with no task A, each in its own
      new module.

Usage: tasks.py [--check]   (--check: rebuild and compare with the committed file)
"""
import itertools, json, random, sys, pathlib

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
SEED = 42
KS = (3, 5, 8)
SETS_PER_CELL = 10          # task sets per (workload, k); see PREREG.md
# The newest of the 12 anchors' bases (2026-03-18); every helper predates it.
W2_BASE = "4b2b4bf0ac2707dc9c4d51cabfa72168eaea95fe"
MECHS = ("rename", "signature", "rettype")


def cooperbench_tasks():
    root = DATA / "cooperbench" / "dataset"
    out = {}
    for t in sorted(root.glob("*_task/task*")):
        feats = sorted(int(p.name[len("feature"):]) for p in t.glob("feature*") if p.is_dir())
        out[(t.parent.name, int(t.name[len("task"):]))] = feats
    return out


def w1(rng):
    tasks = cooperbench_tasks()
    sets = {}
    team3 = json.load(open(DATA / "cooperbench" / "dataset" / "subsets" / "team3_250.json"))["tasks"]
    pool3 = [(e["repo"], e["task_id"], sorted(rng.choice(e["pairs"]))) for e in team3]
    rng.shuffle(pool3)
    sets[3] = [{"repo": r, "task_id": t, "features": f} for r, t, f in pool3[:SETS_PER_CELL]]
    for k in KS:
        if k == 3:
            continue
        pool = [(r, t, sorted(rng.sample(fs, k))) for (r, t), fs in sorted(tasks.items()) if len(fs) >= k]
        rng.shuffle(pool)
        sets[k] = [{"repo": r, "task_id": t, "features": f} for r, t, f in pool[:SETS_PER_CELL]]
    return sets


def stale_instances():
    rows = [json.loads(l) for l in open(DATA / "stale-bench" / "results" / "realstale_batch.jsonl")]
    return sorted(rows, key=lambda r: r["id"])


def w2_w3(rng):
    rows = stale_instances()
    helpers = sorted({r["symbol"] for r in rows})
    by = {(r["symbol"], r["mechanism"]): r["id"] for r in rows}
    w2, w3 = {}, {}
    for k in KS:
        w2[k], w3[k] = [], []
        for s in range(SETS_PER_CELL):
            hs = sorted(rng.sample(helpers, k))
            off = rng.randrange(3)
            w2[k].append({"base": W2_BASE, "instances": [by[(h, MECHS[(i + off) % 3])] for i, h in enumerate(hs)]})
            w3[k].append({"base": W2_BASE, "helpers": sorted(rng.sample(helpers, k))})
    return w2, w3


def build():
    rng = random.Random(SEED)
    w1s = w1(rng)
    w2s, w3s = w2_w3(rng)
    out = {"seed": SEED, "sets_per_cell": SETS_PER_CELL, "ks": list(KS), "w2_base": W2_BASE, "workloads": {}}
    for name, sets in (("W1", w1s), ("W2", w2s), ("W3", w3s)):
        out["workloads"][name] = {str(k): [dict(v, id=f"{name}-k{k}-s{i:02d}") for i, v in enumerate(sets[k])]
                                  for k in KS}
    return out


if __name__ == "__main__":
    new = build()
    path = HERE / "tasksets.json"
    if "--check" in sys.argv:
        old = json.load(open(path))
        sys.exit(0 if old == new else "tasksets.json differs from a rebuild")
    json.dump(new, open(path, "w"), indent=1)
    for w, cells in new["workloads"].items():
        print(w, {k: len(v) for k, v in cells.items()})
