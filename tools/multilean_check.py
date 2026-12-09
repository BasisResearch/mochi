"""Brute force for C29's statements (spec/Mochi/BuildCache/Multi.lean), before the proofs.

Mirrors the Lean definitions one for one (withToolchain, pkgSteps, pickFor, takeFit,
lruSelect, Acct, firsts, close, gc, toolchainGc) on random small inputs and checks:

  put_toolchain   every record put computes from withToolchain tc records (@toolchain, tc)
  get_toolchain   every planned output comes from a key whose recorded @toolchain values
                  are all the workspace's; a record put under tc is never Valid under tc' != tc
  pkg_pins        a package step records the toolchain, the platform and every pin; it is
                  Valid only where every pin and the toolchain agree
  pick_sound      pickFor tc returns only a tool built for tc
  lru_perm        kept ++ evicted is a permutation of the input
  lru_pinned      pinned items are kept; evicted items are unpinned
  lru_order       every evicted item was used no more recently than every kept unpinned one
  lru_budget      the accounted cost of what is kept is within budget, or only pinned items are kept
  gc_sub          every record of gc's index is the first record of its key in the old index
  gc_ordered      gc's index is Ordered (any input)
  gc_covers       every output blob of every kept record is among the blobs gc keeps
  gc_budget       the blobs gc keeps fit the budget (sum of sizes, each counted once) or
                  every selected record is pinned
  gc_pinned       on an Ordered index whose pinned keys are closed under deps, every pinned
                  key survives
  gc_evicted      on an Ordered index, a selected key that gc drops has a dep gc dropped
  tc_gc           toolchains in use are never removed, LRU order, total within budget or
                  only in-use toolchains remain

`--mutants` runs each check against a deliberately broken variant and expects it to fail.
Usage: python3 tools/multilean_check.py SEED N [--mutants]
"""
import random, sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__file__))
from build_cache_check import find, valid_set, recorded, scan, ordered, put_records, put_append

TC = '@toolchain'
MUT = set()  # active mutants

# ---- definitions (mirror Multi.lean) ----
def with_toolchain(tc, units):
    if 'no_tc' in MUT: return units
    return [(n, [(TC, tc)] + ins, deps, outs) for (n, ins, deps, outs) in units]

def pkg_steps(tc, plat, pins, pkgs):
    out = []
    for p, os_ in pkgs:
        if not os_: continue
        own = [] if 'pkg_no_own_pin' in MUT else [('@pin/' + p, dict(pins).get(p, ''))]
        ins = [(TC, tc)] + own + [('@platform', plat)] + [('@pin/' + n, r) for n, r in pins]
        if 'pkg_no_pins' in MUT: ins = [(TC, tc), ('@platform', plat)] + own
        out.append(('@pkg:' + p, ins, [], [('@pkg/' + p + '/' + q, h) for q, h in os_]))
    return out

def pick_for(tc, built):
    if 'pick_any' in MUT: return built[0][1] if built else None
    for t, p in built:
        if t == tc: return p
    return None

def take_fit(add, val, budget, s, xs):
    k, d = [], []
    for i, x in enumerate(xs):
        s2 = add(s, x)
        if val(s2) <= budget:
            k.append(x); s = s2
        elif 'fit_skip' in MUT:  # skip the one that does not fit and go on: breaks LRU order
            d.append(x)
        else:
            return k, list(xs[i:]), s
    return k, d, s

def lru_select(used, pinned, add, val, budget, s0, xs):
    pin = [x for x in xs if pinned(x)]
    s = s0
    if 'pin_uncounted' not in MUT:
        for x in pin: s = add(s, x)
    rest = [x for x in xs if not pinned(x)]
    if 'no_sort' not in MUT:
        rest = sorted(rest, key=lambda x: -used(x))  # stable, most recent first (mergeSort)
    k, d, s = take_fit(add, val, budget, s, rest)
    return pin + k, d, s

class Acct:
    def __init__(self, seen=frozenset(), blobs=(), total=0):
        self.seen, self.blobs, self.total = seen, blobs, total

def acct_add(size):
    def add(a, r):
        for _, h in r[1][2]:
            if h in a.seen: continue
            a = Acct(a.seen | {h}, (h,) + a.blobs, a.total + (0 if 'acct_no_size' in MUT else size(h)))
        return a
    return add

def firsts(idx):
    seen, out = set(), []
    for k, e in idx:
        if k in seen: continue
        seen.add(k); out.append((k, e))
    return out

def close(sel, idx):
    seen, kept, out = set(), set(), []
    for k, e in idx:
        if k in seen and 'close_dups' not in MUT: continue
        seen.add(k)
        if k in sel and (all(d in kept for d in e[1]) or 'no_closure' in MUT):
            kept.add(k); out.append((k, e))
    return out

def gc_select(used, size, pinned, budget, idx):
    return lru_select(lambda r: used(r[0]), lambda r: pinned(r[0]), acct_add(size),
                      lambda a: a.total, budget, Acct(), firsts(idx))

def gc(used, size, pinned, budget, idx):
    k, _, a = gc_select(used, size, pinned, budget, idx)
    return close({r[0] for r in k}, idx), list(a.blobs)

def toolchain_gc(budget, ts):  # ts: (name, size, used, in_use)
    k, d, _ = lru_select(lambda t: t[2], lambda t: t[3], lambda s, t: s + t[1], lambda s: s, budget, 0, ts)
    return k, d

# ---- random inputs ----
PATHS = ['a', 'b', 'c']; HS = ['0', '1']; KEYS = ['k0', 'k1', 'k2', 'k3', 'k4']; BL = ['x', 'y', 'z', 'w']
TCS = ['tA', 'tB']

def rand_entry(r):
    ins = [(r.choice(PATHS + [TC]), r.choice(HS + TCS)) for _ in range(r.randint(0, 2))]
    deps = [r.choice(KEYS) for _ in range(r.randint(0, 2))]
    outs = [(r.choice(['p', 'q', 's']), r.choice(BL)) for _ in range(r.randint(0, 2))]
    return (ins, deps, outs)

def rand_units(r):
    names = [f'u{i}' for i in range(r.randint(1, 4))]
    us = []
    for i, n in enumerate(names):
        deps = [names[j] for j in range(i) if r.random() < 0.4]
        ins = [(r.choice(PATHS), r.choice(HS)) for _ in range(r.randint(0, 2))]
        us.append((n, ins, deps, [(f'{n}.o', r.choice(HS))]))
    return us

fails = {}
def ok(name, cond):
    if not cond: fails[name] = fails.get(name, 0) + 1

def check_toolchain(r):
    us = rand_units(r)
    tc, tc2 = r.sample(TCS, 2)
    old = [(r.choice(KEYS), rand_entry(r)) for _ in range(r.randint(0, 3))]
    new, known = put_append(old, with_toolchain(tc, us))
    recs, _ = put_records(with_toolchain(tc, us))
    ok('put_toolchain', all((TC, tc) in rec[1][0] for rec in recs))
    full = old + new
    # a workspace that agrees with the units' inputs but runs tc2
    ws = {p: h for _, ins, _, _ in us for p, h in ins}
    ws[TC] = tc2
    V = valid_set(full, ws)
    first_of = {}
    for k, e in full: first_of.setdefault(k, e)
    for rec in recs:
        if first_of.get(rec[0]) == rec[1]:  # the record is its key's meaning (no collision)
            ok('get_toolchain_sep', rec[0] not in V)
    _, plan = scan(full, ws)
    for p, h in plan:
        ok('get_toolchain', any(k in V and (p, h) in find(full, k)[2] and
                                all(ws.get(q) == v for q, v in recorded(full, k) if q == TC) for k, _ in full))

def tc_only(idx):
    if 'no_tc_filter' in MUT: return idx
    return [(k, e) for k, e in idx if any(p == TC for p, _ in e[0])]

def tc_plan(ws, idx):
    return scan(tc_only(idx), ws) if TC in ws else scan(idx, ws)

def check_tcplan(r):
    # entries with and without a toolchain; a workspace agreeing with many of them
    idx = [(r.choice(KEYS), rand_entry(r)) for _ in range(r.randint(1, 6))]
    ws = {p: h for _, e in idx for p, h in e[0] if p != TC}
    if r.random() < 0.8: ws[TC] = r.choice(TCS)
    _, plan = tc_plan(ws, idx)
    if TC in ws:
        sub = tc_only(idx); V = valid_set(sub, ws)
        for o in plan:  # tcPlan_toolchain
            ok('tcplan_toolchain', any(k in V and o in find(sub, k)[2] and (TC, ws[TC]) in find(sub, k)[0]
                                       for k, _ in sub))
    else:
        ok('tcplan_none', plan == scan(idx, ws)[1])

def check_pkg(r):
    tc = r.choice(TCS); pins = [(n, r.choice(HS)) for n in ['m', 'b'] if r.random() < 0.8]
    pkgs = [('m', [('lib/M.olean', r.choice(BL))]), ('b', [] if r.random() < 0.3 else [('lib/B.olean', 'y')]),
            ('c', [('lib/C.olean', r.choice(BL))])]
    if r.random() < 0.7: pins = pins + [('c', r.choice(HS))]
    # put makes steps only for checked-out packages (each has a pin), as the shell does
    pkgs = [(p, os_) for p, os_ in pkgs if p in dict(pins)]
    steps = pkg_steps(tc, 'plat', pins, pkgs)
    for n, ins, deps, outs in steps:
        ok('pkg_pins', (TC, tc) in ins and ('@platform', 'plat') in ins and all(('@pin/' + a, b) in ins for a, b in pins))
        ok('pkg_paths', all(q.startswith('@pkg/') for q, _ in outs))
    recs, _ = put_records(steps)
    ws = {TC: tc, '@platform': 'plat'}
    for a, b in pins: ws['@pin/' + a] = b
    # pkg_get_all: in a workspace with every pin, get plans every package's outputs
    # (each package its own key: pkgSteps_keyText_ne)
    if all(a in dict(pins) for a, _ in pkgs):
        _, plan = scan(recs, ws)
        ok('pkg_get_all', all(o in plan for _, _, _, outs in steps for o in outs))
    if pins and r.random() < 0.5:
        a, b = r.choice(pins); ws['@pin/' + a] = '1' if b == '0' else '0'
        V = valid_set(recs, ws)
        ok('pkg_pin_sep', not any(k in V for k, _ in recs))
    else:
        V = valid_set(recs, ws)
        ok('pkg_get', all(k in V for k, _ in recs))

def check_pick(r):
    built = [(r.choice(TCS + ['tC']), f'/lf{i}') for i in range(r.randint(0, 3))]
    tc = r.choice(TCS)
    p = pick_for(tc, built)
    ok('pick_sound', p is None or (tc, p) in built)

def multiset_eq(a, b):
    return sorted(map(repr, a)) == sorted(map(repr, b))

def check_lru(r):
    n = r.randint(0, 6)
    ts = [(f't{i}', r.randint(0, 5), r.randint(0, 4), r.random() < 0.3) for i in range(n)]
    budget = r.randint(0, 15)
    k, d = toolchain_gc(budget, ts)
    ok('lru_perm', multiset_eq(k + d, ts))
    ok('lru_pinned', all(t in k for t in ts if t[3]) and all(not t[3] for t in d))
    ok('lru_order', all(b[2] <= a[2] for a in k if not a[3] for b in d))
    ok('lru_budget', sum(t[1] for t in k) <= budget or all(t[3] for t in k))

def check_gc(r):
    idx = [(r.choice(KEYS), rand_entry(r)) for _ in range(r.randint(0, 7))]
    used = {k: r.randint(0, 4) for k in KEYS}.get
    sizes = {b: r.randint(0, 4) for b in BL}.get
    pins = {k for k in KEYS if r.random() < 0.25}
    budget = r.randint(0, 10)
    out, blobs = gc(used, sizes, lambda k: k in pins, budget, idx)
    fo = {}
    for k, e in idx: fo.setdefault(k, e)
    ok('gc_sub', all(fo.get(k) == e for k, e in out))
    ok('gc_ordered', ordered(out))
    ok('gc_covers', all(h in blobs for _, e in out for _, h in e[2]))
    sel, _, _ = gc_select(used, sizes, lambda k: k in pins, budget, idx)
    ok('gc_budget', sum(sizes(h) for h in set(blobs)) <= budget or all(k in pins for k, _ in sel))
    ok('gc_budget_acct', sum(sizes(h) for h in blobs) <= budget or all(k in pins for k, _ in sel))
    kept = {k for k, _ in out}
    if ordered(idx):
        closed = all(d in pins and d in fo for k in pins if k in fo for d in fo[k][1])
        if closed:
            ok('gc_pinned', all(k in kept for k in pins if k in fo))
        for k, e in firsts(idx):
            if k in {x for x, _ in sel} and k not in kept:
                ok('gc_evicted', any(d not in kept for d in e[1]))

CHECKS = [check_toolchain, check_tcplan, check_pkg, check_pick, check_lru, check_gc]
MUTANTS = {  # mutant -> a check name it must break
    'no_tc': 'put_toolchain', 'no_tc_filter': 'tcplan_toolchain', 'pkg_no_pins': 'pkg_pins', 'pkg_no_own_pin': 'pkg_get_all', 'pick_any': 'pick_sound',
    'fit_skip': 'lru_order', 'no_sort': 'lru_order', 'pin_uncounted': 'lru_budget',
    'acct_no_size': 'gc_budget', 'no_closure': 'gc_ordered', 'close_dups': 'gc_sub',
}

def run(seed, n):
    fails.clear(); r = random.Random(seed)
    for _ in range(n):
        for c in CHECKS: c(r)
    return dict(fails)

if __name__ == '__main__':
    seed, n = int(sys.argv[1]), int(sys.argv[2])
    f = run(seed, n)
    if f: print('multilean_check: FAIL', f); sys.exit(1)
    print(f'multilean_check: {n} rounds x {len(CHECKS)} checks: ok')
    if '--mutants' in sys.argv:
        bad = []
        for m, name in MUTANTS.items():
            MUT.clear(); MUT.add(m); f = run(seed, n); MUT.clear()
            print(f'  mutant {m}: {"caught by " + ",".join(sorted(f)) if name in f else "NOT CAUGHT (" + name + "), only " + ",".join(sorted(f))}')
            if name not in f: bad.append(m)
        if bad: sys.exit(1)
