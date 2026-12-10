#!/usr/bin/env python3
"""C15a-R1: brute force of `put` keeping the cache consistent (spec/Mochi/BuildCache/Consistent.lean).

A module's outputs are not a function of its inputs: Lean stores linter warnings with
the module's absolute source path, so a module with a warning differs between two
checkouts. A record `put` adds says "built against these dependency outputs"; if the
cache already serves a dependency with other outputs, a fresh workspace gets both and
Lake rebuilds the dependent, and since the first record for a key wins, the bad record
shadows good ones for that source for good.

Model: modules form a random DAG; a build in directory D produces, for module m, outputs
(m, src, D if m warns else '', the outputs of m's imports as built here). `put` appends
records keyed by (src, imports' keys); `get` places every valid record. Lake "rebuilds"
a placed module whose recorded dependency outputs differ from the placed ones.

Checked, over random sequences of builds (from scratch in some directory, or after a
get), edits and puts:
1. consistency (putAppendC): every record put adds has, for every dependency, exactly
   the outputs the cache serves for it; so a get places no module Lake rebuilds;
2. progress: after a build that started from the cache's outputs, a put leaves every
   module of that source valid (nothing is lost for good);
3. the old putAppend (mutant --old) does place modules Lake rebuilds.

Usage: python3 tools/build_cache_consistent_check.py SEED N [--old]
"""
import random, sys


def gen_dag(r):
    n = r.randint(2, 7)
    imps = {m: sorted(r.sample(range(m), r.randint(0, min(m, 3)))) for m in range(n)}
    warns = {m: r.random() < 0.4 for m in range(n)}
    return n, imps, warns


def key_of(src, m, imps, keys):
    return (m, src[m], tuple(keys[d] for d in imps[m]))


def keys_for(n, imps, src):
    ks = {}
    for m in range(n):
        ks[m] = key_of(src, m, imps, ks)
    return ks


def build(n, imps, warns, src, d, placed):
    """Outputs per module: placed ones are reused unless Lake rebuilds them."""
    outs = {}
    for m in range(n):
        p = placed.get(m)
        if p is not None and all(p['deps'][i] == outs[x] for i, x in enumerate(imps[m])):
            outs[m] = p['outs']
        else:
            outs[m] = ('o', m, src[m], d if warns[m] else '', tuple(outs[x] for x in imps[m]))
    return outs


def put(index, n, imps, src, outs, old_mode):
    """Records: (key, deps keys, outs, deps' outs). putAppend, or putAppendC."""
    ks = keys_for(n, imps, src)
    have = {k: rec for k, rec in index}
    bad = set()
    new = []
    for m in range(n):                      # dependency order
        k = ks[m]
        rec = {'outs': outs[m], 'deps': [outs[x] for x in imps[m]], 'depkeys': [ks[x] for x in imps[m]]}
        if old_mode:
            if k not in have and k not in {kk for kk, _ in new}:
                new.append((k, rec))
            continue
        div = k in have and have[k]['outs'] != rec['outs']
        if div or any(dk in bad for dk in rec['depkeys']):
            bad.add(k)
            continue
        if k not in have and k not in {kk for kk, _ in new}:
            new.append((k, rec))
    return index + new


def get(index, n, imps, src):
    ks = keys_for(n, imps, src)
    first = {}
    for k, rec in index:
        first.setdefault(k, rec)
    placed = {}
    for m in range(n):
        if ks[m] in first and all(ks[x] in placed_keys for x in imps[m]
                                  for placed_keys in [{ks[y] for y in placed}]):
            placed[m] = first[ks[m]]
    return placed


def rebuilt(placed, imps):
    """Placed modules Lake rebuilds: a dependency placed with other outputs than recorded."""
    out = []
    for m, rec in placed.items():
        for i, x in enumerate(imps[m]):
            if x in placed and placed[x]['outs'] != rec['deps'][i]:
                out.append(m)
    return out


def main():
    seed, n_iter = int(sys.argv[1]), int(sys.argv[2])
    old_mode = '--old' in sys.argv
    r = random.Random(seed)
    st = dict(runs=0, puts=0, gets=0, rebuilt=0, inconsistent=0, progress_bad=0)
    for _ in range(n_iter):
        n, imps, warns = gen_dag(r)
        src = {m: 0 for m in range(n)}
        index = []
        st['runs'] += 1
        for step in range(r.randint(2, 8)):
            if r.random() < 0.4:                       # an edit
                m = r.randrange(n); src[m] += 1
            d = 'dir%d' % r.randrange(4)
            from_cache = r.random() < 0.5
            placed = get(index, n, imps, src) if from_cache else {}
            if from_cache:
                st['gets'] += 1
                rb = rebuilt(placed, imps)
                st['rebuilt'] += bool(rb)
            outs = build(n, imps, warns, src, d, placed)
            index = put(index, n, imps, src, outs, old_mode)
            st['puts'] += 1
            # 1. every record's dependency outputs are what the cache serves
            first = {}
            for k, rec in index:
                first.setdefault(k, rec)
            for k, rec in index:
                if first[k] is not rec: continue
                for dk, do in zip(rec['depkeys'], rec['deps']):
                    if dk in first and first[dk]['outs'] != do:
                        st['inconsistent'] += 1
            # 2. after a build from the cache, a put leaves every module valid
            if from_cache and not old_mode:
                pl = get(index, n, imps, src)
                if len(pl) != n or rebuilt(pl, imps):
                    st['progress_bad'] += 1
    print(f"build_cache_consistent_check seed {seed}{' (old putAppend)' if old_mode else ''}: {st}")
    bad = st['inconsistent'] + st['progress_bad'] + (0 if old_mode else st['rebuilt'])
    if old_mode:
        sys.exit(0 if st['rebuilt'] else 1)
    sys.exit(1 if bad else 0)


main()
