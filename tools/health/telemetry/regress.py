#!/usr/bin/env python3
"""Is the newest client build slower than the one before it? Prints one line per finding.

A fixed "25% worse" rule is useless here: `land` mixes small projects (0.4 s) with Mochi
itself (30 s and more), and two random halves of ONE build differ by that much 4 times in
10 (vibux, 2026-12-29). So projects are compared separately, samples from an overloaded
machine are left out, and a slowdown is reported only when it is large AND shuffling the
two builds' samples together almost never produces one as large.
"""
from collections import defaultdict
import random
import sqlite3
import sys
import time

import cli_metrics

MIN = 20          # samples of an operation each build needs
RATIO = 1.25      # and at least this much slower
FLOOR_MS = 200    # and by at least this much
CHANCE = 0.002    # how often shuffled samples may do as badly
SHUFFLES = 2000
MAX_LOAD = 100    # percent per core; above it the machine is what is slow


def quantile(values, p):
    values = sorted(values)
    return values[min(len(values) - 1, int(p * len(values)))]


def slower(old, new, p, rng):
    a, b = quantile(old, p), quantile(new, p)
    if b < a * RATIO or b - a < FLOOR_MS:
        return None
    pool, worse = old + new, 0
    for _ in range(SHUFFLES):
        rng.shuffle(pool)
        if quantile(pool[len(old):], p) - quantile(pool[:len(old)], p) >= b - a:
            worse += 1
            if worse > CHANCE * SHUFFLES:
                return None
    return a, b


def findings(rows, seed=0):
    """`rows`: (op, ms, code, build, project, load). Only successes: a refusal is quick, not fast."""
    rng = random.Random(seed)
    samples = defaultdict(lambda: defaultdict(list))
    for op, ms, code, build, project, load in rows:
        if build and not code and op != "other" and project and load is not None and load <= MAX_LOAD:
            samples[op, project][build].append(ms)
    out = []
    for (op, project), builds in sorted(samples.items()):
        ready = sorted(b for b, v in builds.items() if len(v) >= MIN)
        if len(ready) < 2:
            continue
        old, new = ready[-2:]
        for p in (0.5, 0.9):
            hit = slower(builds[old], builds[new], p, rng)
            if hit:
                out.append(dict(op=op, project=project, p=int(p * 100), old=old, new=new, old_ms=hit[0], new_ms=hit[1],
                                old_n=len(builds[old]), new_n=len(builds[new])))
    return out


if __name__ == "__main__":
    with sqlite3.connect(cli_metrics.DB.as_uri() + "?mode=ro", uri=True, timeout=2) as db:
        found = findings(db.execute("SELECT op,ms,code,build,project,load FROM samples WHERE at > ?",
                                    (int(time.time()) - 14 * 86400,)))
    for f in found:
        print("{op} on {project}, p{p}: {old_ms} ms on build {old} (n={old_n}) -> "
              "{new_ms} ms on build {new} (n={new_n})".format(**f))
    if not found:
        print("no slowdown found")
    sys.exit(3 if found else 0)
