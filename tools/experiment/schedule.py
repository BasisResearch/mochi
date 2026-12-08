#!/usr/bin/env python3
"""The preregistered run schedule (schedule.json): every (workload, k, task set,
arm, repetition), in a random order fixed by the seed, plus the pilot.

Run id: e1-<n>-<arm>-<taskset id>-r<rep>, e.g. e1-0007-C-W1-k3-s04-r1. The run
directory's name is the run id, and every agent's working directory sits inside
it, so Claude's transcript folder names carry the run id (tracker.py runs).

Usage: schedule.py [--check]
"""
import json, random, sys, pathlib

HERE = pathlib.Path(__file__).resolve().parent
SEED = 2026_12_05
ARMS = ("A", "B", "C", "D")
REPS = 3
PILOT = {"taskset": "W1-k3-s00", "arms": ("A", "C"), "reps": 2}
# Pilot runs added later, (arm, rep): C r2 is arm C on Opus after Mochi protocol 3 (head 61), run on the
# lead's request 2026-12-08 when the Haiku pair stopped over budget.
PILOT_EXTRA = (("C", 2),)
# Two more Opus pairs (Kiran, 2026-12-08: 35% budget), in a random order fixed by the seed: "order" in
# schedule.json's pilot rows says when each runs.
PILOT_MORE = (("A", 3), ("C", 3), ("A", 4), ("C", 4))


def build():
    ts = json.load(open(HERE / "tasksets.json"))
    cells = []
    for w, byk in ts["workloads"].items():
        for k, sets in byk.items():
            for s in sets:
                for arm in ARMS:
                    for rep in range(REPS):
                        cells.append({"workload": w, "k": int(k), "taskset": s["id"], "arm": arm, "rep": rep})
    rng = random.Random(SEED)
    rng.shuffle(cells)
    for i, c in enumerate(cells):
        c["run"] = f"e1-{i:04d}-{c['arm']}-{c['taskset']}-r{c['rep']}"
    pilot = [{"workload": "W1", "k": 3, "taskset": PILOT["taskset"], "arm": a, "rep": r,
              "run": f"e1-pilot-{a}-{PILOT['taskset']}-r{r}"}
             for r in range(PILOT["reps"]) for a in PILOT["arms"]]
    pilot += [{"workload": "W1", "k": 3, "taskset": PILOT["taskset"], "arm": a, "rep": r,
               "run": f"e1-pilot-{a}-{PILOT['taskset']}-r{r}"} for a, r in PILOT_EXTRA]
    more = list(PILOT_MORE)
    random.Random(SEED + 1).shuffle(more)
    pilot += [{"workload": "W1", "k": 3, "taskset": PILOT["taskset"], "arm": a, "rep": r, "order": i + 1,
               "run": f"e1-pilot-{a}-{PILOT['taskset']}-r{r}"} for i, (a, r) in enumerate(more)]
    return {"seed": SEED, "reps": REPS, "arms": list(ARMS), "pilot": pilot, "runs": cells}


if __name__ == "__main__":
    new = build()
    path = HERE / "schedule.json"
    if "--check" in sys.argv:
        sys.exit(0 if json.load(open(path)) == new else "schedule.json differs from a rebuild")
    json.dump(new, open(path, "w"), indent=1)
    print(len(new["runs"]), "runs;", len(new["pilot"]), "pilot runs")
