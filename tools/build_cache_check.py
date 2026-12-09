"""Brute force for C15a's statements (spec/Mochi/BuildCache/Core.lean).

Model: an index is a list of (key, (ins, deps, outs)); a key means its first record.
Valid(k): k's entry's ins are the workspace's and every dep is Valid (least fixpoint).
Checked on random small indexes (cycles, duplicate keys, dangling deps, clashing outs):

  get_sound     every planned (path, hash) is in the outs of a Valid key, and every
                input Recorded for that key (transitively) is the workspace's
  plan_nodup    no path is planned twice
  good_exact    the scan's good set is exactly the Valid keys, when the index is Ordered
                (each first record's deps are keys of earlier records); a subset always
  plan_complete Valid keys whose outs clash with no other Valid key's are all planned
  put_valid     put onto a well-keyed index: every new unit's key is Valid in a
                workspace that agrees with the units' inputs, and the result is Ordered
                if the old index was

  cacheOf       (spec/Mochi/BuildCache/Log.lean) the cache filled from a sequence of trees,
                one put per tree in order, with a build whose records name the tree's own
                inputs: for EVERY tree of the sequence, a fresh workspace of it finds every
                record that tree's build produced valid (complete), and Ordered; and a
                build that misrecords an input breaks completeness (the hypothesis matters)

Usage: python3 tools/build_cache_check.py SEED N
"""
import random, sys, hashlib

def find(idx, k):
    for kk, e in idx:
        if kk == k: return e
    return None

def valid_set(idx, ws):
    """Least fixpoint of Valid."""
    good = set(); changed = True
    while changed:
        changed = False
        for k, _ in idx:
            if k in good: continue
            e = find(idx, k)
            if all(ws.get(p) == h for p, h in e[0]) and all(d in good for d in e[1]):
                good.add(k); changed = True
    return good

def recorded(idx, k):
    out = set(); seen = set(); st = [k]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); e = find(idx, x)
        if e is None: continue
        out |= set(e[0]); st += list(e[1])
    return out

def scan(idx, ws):
    seen, good, claimed, plan = set(), set(), set(), []
    for k, (ins, deps, outs) in idx:
        if k in seen: continue
        seen.add(k)
        if all(ws.get(p) == h for p, h in ins) and all(d in good for d in deps):
            good.add(k)
            ps = [p for p, _ in outs]
            if len(set(ps)) == len(ps) and not (set(ps) & claimed):
                claimed |= set(ps); plan += outs
    return good, plan

def ordered(idx):
    seen = set(); pre = []
    for k, e in idx:
        if k not in seen and not all(d in pre for d in e[1]): return False
        seen.add(k); pre.append(k)
    return True

def key_of(ins, deps):
    t = ''.join(f'i {p} {h}\n' for p, h in ins) + ''.join(f'd {d}\n' for d in deps)
    return hashlib.sha256(t.encode()).hexdigest()

def put_records(units):
    known, out, us = {}, [], list(units)
    for _ in range(len(units)):
        wait = []
        for (name, ins, deps, outs) in us:
            if all(d in known for d in deps):
                ks = [known[d] for d in deps]; k = key_of(ins, ks)
                known[name] = k; out.append((k, (ins, ks, outs)))
            else: wait.append((name, ins, deps, outs))
        if len(wait) >= len(us): break
        us = wait
    return out, known

def put_append(old, units):
    recs, known = put_records(units)
    ks = {k for k, _ in old}
    return [r for r in recs if r[0] not in ks], known

PATHS = ['a', 'b', 'c', 'd']; HS = ['0', '1']; KEYS = ['k0', 'k1', 'k2', 'k3', 'k4']; OUTS = ['x', 'y', 'z', 'w']

def rand_entry(r):
    ins = [(r.choice(PATHS), r.choice(HS)) for _ in range(r.randint(0, 2))]
    deps = [r.choice(KEYS) for _ in range(r.randint(0, 2))]
    outs = [(r.choice(OUTS), r.choice(HS)) for _ in range(r.randint(0, 2))]
    return (ins, deps, outs)

def check(r):
    idx = [(r.choice(KEYS), rand_entry(r)) for _ in range(r.randint(0, 6))]
    ws = {p: r.choice(HS) for p in PATHS if r.random() < 0.85}
    V = valid_set(idx, ws); good, plan = scan(idx, ws)
    # get_sound
    for p, h in plan:
        assert any(k in V and (p, h) in find(idx, k)[2] for k, _ in idx), ('get_sound', idx, ws)
    for k in V:
        for p, h in recorded(idx, k): assert ws.get(p) == h, ('valid_recorded', idx, ws, k)
    # plan_nodup
    ps = [p for p, _ in plan]; assert len(ps) == len(set(ps)), ('plan_nodup', idx)
    # good ⊆ Valid; = when ordered
    assert good <= V, ('good_sound', idx, ws)
    if ordered(idx): assert good == V, ('good_exact', idx, ws, good, V)
    # plan_complete
    for k in good:
        outs = find(idx, k)[2]; mine = [p for p, _ in outs]
        if len(set(mine)) == len(mine) and all(not (set(mine) & {p for p, _ in find(idx, j)[2]}) for j in good if j != k):
            assert all(o in plan for o in outs), ('plan_complete', idx, ws, k)
    return ordered(idx)

def check_put(r):
    # an old well-keyed, ordered index and a DAG of units
    names = [f'u{i}' for i in range(r.randint(1, 5))]
    units = []
    for i, n in enumerate(names):
        deps = [names[j] for j in range(len(names)) if j != i and r.random() < 0.3 and (j < i or r.random() < 0.2)]
        ins = [(r.choice(PATHS), r.choice(HS)) for _ in range(r.randint(0, 2))]
        units.append((n, ins, deps, [(f'{n}.o', r.choice(HS))]))
    r.shuffle(units)
    old_units = [(n, ins, deps, [(f'{n}.o', r.choice(HS))]) for (n, ins, deps, _) in units if r.random() < 0.5]
    old, _ = put_records(old_units)
    old = [rec for rec in old if r.random() < 0.8 or not rec[1][1]]
    if not ordered(old): return
    new, known = put_append(old, units)
    full = old + new
    assert ordered(full), ('put_ordered', old, new)
    ws = {}
    for _, ins, _, _ in units:
        for p, h in ins: ws.setdefault(p, h)
    agree = all(ws.get(p) == h for _, ins, _, _ in units for p, h in ins)
    if not agree: return
    V = valid_set(full, ws)
    for n, k in known.items(): assert k in V, ('put_valid', units, old, n)
    good, _ = scan(full, ws)
    for k in known.values(): assert k in good, ('put_get', units, old)

def check_log(r, faithful=True):
    # one project: a fixed unit graph; each tree gives every path a hash
    names = [f'u{i}' for i in range(r.randint(1, 5))]
    graph = []
    for i, n in enumerate(names):
        deps = [names[j] for j in range(i) if r.random() < 0.4]
        graph.append((n, r.sample(PATHS, r.randint(0, 2)), deps))
    def build(t):
        units = []
        for n, ps, deps in graph:
            ins = [(p, t[p]) for p in ps]
            if not faithful and ins and r.random() < 0.5:
                ins[0] = (ins[0][0], ins[0][1] + 'x')
            units.append((n, ins, deps, [(f'{n}.o', key_of(ins, deps)[:8])]))
        return units
    trees = [{p: r.choice(HS) for p in PATHS} for _ in range(r.randint(1, 5))]
    cache, built = [], []
    for t in trees:
        us = build(t); built.append(us)
        new, _ = put_append(cache, us); cache = cache + new
    assert ordered(cache), ('cacheOf_ordered', trees)
    ok = True
    for t, us in zip(trees, built):
        recs, _ = put_records(us)
        good, _ = scan(cache, t)
        for k, _ in recs:
            if k not in good:
                ok = False
                assert not faithful, ('cacheOf_complete', graph, trees)
    return ok

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == '--log':
    r = random.Random(int(sys.argv[2])); n = int(sys.argv[3])
    for _ in range(n): check_log(r)
    broken = sum(not check_log(r, faithful=False) for _ in range(n))
    assert broken > 0
    print(f'build_cache_check --log: cacheOf complete and ordered on {n} logs; a misrecording build breaks completeness on {broken} of {n}')

elif __name__ == '__main__' and sys.argv[1] != '--traces':
    r = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); o = 0
    for _ in range(n):
        o += check(r); check_put(r)
    print(f'build_cache_check: {n} indexes ({o} ordered), put/get: ok')


def imports_of(src):
    """Port of Mochi.BuildCache.importsOf: tokens after `import` (and the one after)."""
    toks = src.split(); out = []
    for i, t in enumerate(toks):
        if t == 'import' and i + 1 < len(toks):
            out += toks[i + 1:i + 3]
    return out

def trace_imports(spec):
    """TCB check: every in-package import Lake records in a module's trace is found by
    the scanner. Usage: python3 tools/build_cache_check.py --traces spec"""
    import json, os
    lib = os.path.join(spec, '.lake/build/lib/lean'); n = bad = 0
    for root, _, fs in os.walk(lib):
        for f in fs:
            if not f.endswith('.trace'): continue
            stem = os.path.relpath(os.path.join(root, f), lib)[:-6]
            src = os.path.join(spec, stem + '.lean')
            if not os.path.exists(src): continue
            lake = set()
            def walk(x):
                if isinstance(x, list):
                    if len(x) == 2 and x[0] == 'imports' and isinstance(x[1], list):
                        for it in x[1]: lake.add(it[0].split(':')[0].split(' ')[0])
                    for y in x: walk(y)
            walk(json.load(open(os.path.join(root, f)))['inputs'])
            mine = set(imports_of(open(src).read())); n += 1
            if not lake <= mine: bad += 1; print('MISSED', stem, lake - mine)
    print(f'trace_imports: {n} modules, {bad} with an import the scanner missed')
    return bad == 0

if __name__ == '__main__' and sys.argv[1] == '--traces':
    sys.exit(0 if trace_imports(sys.argv[2]) else 1)
