#!/usr/bin/env python3
"""P4's latency and peak RSS before and after it handles theorems both sides added.

Runs `smalllandprofile p4-semantics bench` (spec/Mochi/Foot/Check/P4Semantics.lean), one process per measurement so
that peak RSS belongs to one rule, alternating which rule goes first. `none` is
the same process with no rule: setup and the code around the rule.

  unchanged  main did not change the file (the ordinary landing): no rule runs
  apart      main and the workspace changed different theorems of the file
  changed    both changed the proof of one theorem
  added      both added one theorem (before: left to conflict)

Usage: tools/p4_semantics_bench.py [--bin PATH] [--theorems N] [--iterations K]
                                   [--runs R] [--limit RATIO]
Prints JSON. With --limit, exit 1 if `after` exceeds `before` by more than that
ratio in median latency or peak RSS on `unchanged` or `apart`.
"""
import argparse, json, os, statistics, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ap = argparse.ArgumentParser()
ap.add_argument("--bin", default=os.path.join(root, "spec/.lake/build/bin/smalllandprofile"))
ap.add_argument("--theorems", type=int, default=300)
ap.add_argument("--iterations", type=int, default=15)
ap.add_argument("--runs", type=int, default=6)
ap.add_argument("--limit", type=float)
a = ap.parse_args()
RSS_UNIT = 1 if sys.platform == "darwin" else 1024


def once(scenario, rule):
    with tempfile.TemporaryFile() as out:
        argv = [a.bin, "p4-semantics", "bench", scenario, rule, str(a.theorems), str(a.iterations)]
        pid = os.posix_spawn(a.bin, argv, os.environ, file_actions=[(os.POSIX_SPAWN_DUP2, out.fileno(), 1)])
        _, status, usage = os.wait4(pid, 0)
        if status:
            sys.exit(f"{' '.join(argv)}: status {status}")
        out.seek(0)
        row = json.loads(out.read())
    row["rss_mib"] = usage.ru_maxrss * RSS_UNIT / 2**20
    return row


report, over = [], []
for scenario in ("unchanged", "apart", "changed", "added"):
    rows = {"none": [], "before": [], "after": []}
    for i in range(a.runs):
        for rule in (("none", "before", "after") if i % 2 == 0 else ("after", "before", "none")):
            rows[rule].append(once(scenario, rule))
    got = {rule: {"ms": round(statistics.median(r["median_ns"] for r in rs) / 1e6, 3),
                  "min_ms": round(min(r["min_ns"] for r in rs) / 1e6, 3),
                  "peak_rss_mib": round(statistics.median(r["rss_mib"] for r in rs), 1),
                  "max_rss_mib": round(max(r["rss_mib"] for r in rs), 1),
                  "dropped": rs[0]["dropped"]} for rule, rs in rows.items()}
    report.append({"scenario": scenario, **got})
    if a.limit and scenario in ("unchanged", "apart"):
        for key in ("ms", "peak_rss_mib"):
            if got["after"][key] > a.limit * got["before"][key]:
                over.append(f"{scenario} {key}: {got['before'][key]} -> {got['after'][key]}")
print(json.dumps({"theorems": a.theorems, "iterations": a.iterations, "runs": a.runs, "results": report}, indent=1))
if over:
    sys.exit("over the limit: " + "; ".join(over))
