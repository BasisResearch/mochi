"""Brute-force checks behind C11 (tombstone compaction behind a horizon),
`Lines/Compact.lean`.

`compact X g` (on Track 1's graph state G = verts, edges, kills): drop the
vertices in X and every edge touching them; for every path a -> x1 -> ... ->
xn -> b with a, b not in X and every xi in X (n >= 1), add the pseudo-edge
(a, b, c) where c is the creator of the last hop xn -> b, and give it the kills
of that last hop. (A line's incoming edges keep their creators and kills, so
aliveness and zombies of the remaining lines are unchanged; reachability among
the remaining vertices is unchanged by path contraction.)

A line x is *dead* in ops if it is inserted and every incoming edge is killed.
For a history ops ++ more (split at k), x is *behind the horizon* if it is dead
in ops and some delete q of x in ops is in the past of every op of more.

  K1 compact_denotes  for any set X of dead lines of ops:
                      flatten(compact X (canon ops)) = flatten(canon ops)
                      (= the tombstone spec's denotation).
  K2 compact_apply    for X behind the horizon: folding `apply` over more from
                      compact X (canon ops) never fails, and gives
                      compact X (canon (ops ++ more)) (as sets).
  K3 compacted_spec   its flattening is the spec's denotation of ops ++ more.
  K4 still_dead       X is still dead in ops ++ more.
  K5 horizon_needed   with X dead in ops but NOT behind the horizon, count the
                      histories where folding more fails or K2/K3 break
                      (evidence that the horizon condition is needed, not a check).
  size                vertices/edges after maximal compaction vs live lines.

Usage: python3 compact_check.py SEED COUNT [--sizes]
"""
import itertools, random, sys
from collections import Counter
import lines_bruteforce as L
from nd_stress import forked_history
import tomb_check as T
import incr_check as I
S, E = L.START, L.END


def dead_lines(ops):
    """Inserted lines all of whose incoming edges are killed."""
    verts, edges, kills = I.canon(ops)
    killed = {k[0] for k in kills}
    out = []
    for v in verts:
        inc = [e for e in edges if e[1] == v]
        if inc and all(e in killed for e in inc):
            out.append(v)
    return out


def compact(X, g, dedupe=True):
    X = set(X)
    verts, edges, kills = g
    keep = [e for e in edges if e[0] not in X and e[1] not in X]
    out = {}
    for e in edges:
        if e[0] in X: out.setdefault(e[0], []).append(e)
    pseudo = []  # (pseudo-edge, last hop)
    for e in edges:
        if e[0] in X or e[1] not in X: continue
        # paths a -> e[1] -> ... through X, ending at a non-X vertex
        seen, st = set(), [e[1]]
        while st:
            x = st.pop()
            if x in seen: continue
            seen.add(x)
            for h in out.get(x, []):
                if h[1] in X: st.append(h[1])
                else: pseudo.append(((e[0], h[1], h[2]), h))
    kill_of = {}
    for k in kills: kill_of.setdefault(k[0], []).append(k[1])
    if dedupe:
        # one pseudo-edge per (src, dst, dead): every creator behind the horizon
        # is seen by every later delete, so they are interchangeable
        killed = {k[0] for k in kills}
        best = {}
        for p, h in pseudo:
            key = (p[0], p[1], h in killed)
            if key not in best or p[2] < best[key][0][2]: best[key] = (p, h)
        pseudo = list(best.values())
    new_edges = keep + [p for p, _ in pseudo]
    new_kills = [k for k in kills if k[0] in set(keep)] + \
        [(p, q) for p, h in pseudo for q in kill_of.get(h, [])]
    return [v for v in verts if v not in X], new_edges, new_kills


def sets(g):
    """Vertices, and edges as (src, dst, dead): creators of pseudo-edges are
    representatives, so compare up to them."""
    verts, edges, kills = g
    killed = {k[0] for k in kills}
    return frozenset(verts), frozenset((e[0], e[1], e in killed) for e in edges)


def stress(rng, m):
    """m concurrent inserts around one line, all seen and deleted by one
    agent, then a few more edits on top: the dead lines form one wide
    component (the pseudo-edge worst case)."""
    ops, nid = [], 0
    def mk(raw, past):
        nonlocal nid
        o = L.Op(nid, raw, past); nid += 1; ops.append(o); return o
    a = mk(('ins', 'L0', S, E), set())
    b = mk(('ins', 'L1', 'L0', E), {a.id})
    base = {a.id, b.id}
    conc = []
    for _ in range(m):
        u, v = rng.choice([(S, 'L0'), ('L0', 'L1'), ('L1', E)])
        conc.append(mk(('ins', 'L%d' % nid, u, v), set(base)))
    seen = base | {o.id for o in conc}
    for o in conc:
        d = mk(('del', o.raw[1]), set(seen)); seen.add(d.id)
    return ops


def fold(more, g):
    for o in more:
        g = I.apply(o, g)
        if g is None: return None
    return g


def behind(ops, more, x):
    dels = [q for q in ops if q.raw == ('del', x)]
    return any(all(q.id in o.past for o in more) for q in dels)


def policy(g, cands):
    """Which candidates (dead, behind the horizon) to remove: repeatedly
    remove a tombstone if contracting it does not add edges, until nothing
    changes. (One greedy pass leaves tombstones that a later removal would
    have made free: on the long histories it kept 23 of 142 against 1.)"""
    X, cur = [], len(g[1])
    changed = True
    while changed:
        changed = False
        for x in cands:
            if x in X: continue
            n = len(compact(X + [x], g)[1])
            if n <= cur: X.append(x); cur = n; changed = True
    return X


_memo = {}
def spec(ops):
    key = tuple(o.id for o in ops), id(ops[0]) if ops else None
    if key not in _memo: _memo[key] = T.denotes(ops)
    return _memo[key]


def subsets(xs, rng, n=4):
    yield list(xs)
    for _ in range(n):
        yield [x for x in xs if rng.random() < 0.5]


def check(rng, count, f, worst, worstp):
    for t in range(count):
        if t % 2:
            ops_all = forked_history(rng, base=rng.randrange(1, 5), extra=rng.randrange(2, 7))
        else:
            ops_all = L.random_history(rng, n_agents=3, n_ops=rng.randrange(4, 9))
        f['histories'] += 1
        _memo.clear()
        for k in range(len(ops_all) + 1):
            ops, more = ops_all[:k], ops_all[k:]
            g0 = I.canon(ops)
            dl = dead_lines(ops)
            if not dl: continue
            f['splits with dead lines'] += 1
            fl0 = I.flatten(g0)
            sp0 = spec(ops)
            for X in subsets(dl, rng):
                f['K1 cases'] += 1
                fx = I.flatten(compact(X, g0))
                if fx != fl0: f['K1 FAIL vs uncompacted'] += 1
                if fx != sp0: f['K1 FAIL vs spec'] += 1
                if I.flatten(compact(X, g0, dedupe=False)) != fl0: f['K1 FAIL (no dedupe)'] += 1
            hz = [x for x in dl if behind(ops, more, x)]
            nothz = [x for x in dl if x not in hz]
            spall = spec(ops_all)
            for X in subsets(hz, rng, 2):
                if not X: continue
                f['K2 cases'] += 1
                if more: f['K2 cases with later ops'] += 1
                g = fold(more, compact(X, g0))
                if g is None: f['K2 FAIL fold stuck'] += 1; continue
                g_nd = fold(more, compact(X, g0, dedupe=False))
                if g_nd is None or I.flatten(g_nd) != spall: f['K3 FAIL (no dedupe)'] += 1
                if sets(g) != sets(compact(X, I.canon(ops_all))): f['K2 FAIL not compact of all'] += 1
                if I.flatten(g) != spall: f['K3 FAIL vs spec'] += 1
                if not set(X) <= set(dead_lines(ops_all)): f['K4 FAIL revived'] += 1
                if len(X) == len(hz) and spall is not None:
                    live = len(spall)
                    v, e, _ = g
                    f['size samples'] += 1
                    f['size verts excess'] += len(v) - live
                    f['size edges'] += len(e)
                    f['size edges uncompacted'] += len(I.canon(ops_all)[1])
                    worst[0] = max(worst[0], len(e) / (2 * live + 2))
            if hz and spall is not None:
                gp = fold(more, compact(policy(g0, hz), g0))
                if gp is None or I.flatten(gp) != spall: f['policy FAIL'] += 1
                else:
                    base = len(spall) + len(nothz) + 1
                    worstp[0] = max(worstp[0], (len(gp[0]) + len(gp[1])) / base)
            if nothz and more:
                X = nothz
                f['K5 cases'] += 1
                g = fold(more, compact(X, g0))
                if g is None: f['K5 fold stuck (horizon needed)'] += 1
                elif I.flatten(g) != spall: f['K5 wrong result (horizon needed)'] += 1
def sizes(rng, f):
    # the quadratic case: k lines inserted just before x and k just after x,
    # concurrently, then x deleted: contraction gives k*k pseudo-edges
    for k in (2, 4, 8, 16):
        ops, nid = [], 0
        def mk(raw, past):
            o = L.Op(len(ops), raw, past); ops.append(o); return o
        a = mk(('ins', 'L0', S, E), set())
        cs = [mk(('ins', 'L%d' % len(ops), S, 'L0'), {a.id}) for _ in range(k)]
        ds = [mk(('ins', 'L%d' % len(ops), 'L0', E), {a.id}) for _ in range(k)]
        seen = {o.id for o in ops}
        mk(('del', 'L0'), seen)
        X = dead_lines(ops)
        g = compact(X, I.canon(ops))
        gp = compact(policy(I.canon(ops), X), I.canon(ops))
        print('quadratic k=%d live=%d edges uncompacted=%d compacted=%d policy=%d' %
              (k, len(g[0]), len(I.canon(ops)[1]), len(g[1]), len(gp[1])))
    # long histories (no spec run): two editors, frequent concurrent edits and
    # syncs. A conflict (a zombie, or two live lines in no order) is resolved
    # the way a person would: a fully synced editor deletes one of the lines.
    # Then compact every line behind the horizon of all later ops (here: dead
    # and seen deleted by both editors), with and without the policy.
    for n in (100, 200, 300):
        long_history(rng, n, f)


def offending(g):
    """A line to delete to resolve a conflict in g (None if g flattens)."""
    verts, edges, kills = g
    dead = {k[0] for k in kills}
    adj = {}
    for a, b, _ in edges: adj.setdefault(a, set()).add(b)
    live = []
    for v in verts:
        inc = [e for e in edges if e[1] == v]
        al = [e for e in inc if e not in dead]
        if al and len(al) < len(inc): return v      # zombie
        if al: live.append(v)
    def reach(a):
        seen, st = set(), [a]
        while st:
            for y in adj.get(st.pop(), ()):
                if y not in seen: seen.add(y); st.append(y)
        return seen
    R = {v: reach(v) for v in live}
    for a, b in itertools.combinations(live, 2):
        if (b in R[a]) == (a in R[b]): return max(a, b, key=lambda x: int(x[1:]))
    return None


def long_history(rng, n, f):
    ops, views = [], [set(), set()]
    def emit(raw, v):
        o = L.Op(len(ops), raw, set(v)); ops.append(o); return o
    while len(ops) < n:
        a = rng.randrange(2)
        if rng.random() < 0.3: views[a] |= views[1 - a]
        g = I.canon([o for o in ops if o.id in views[a]])
        x = offending(g)
        if x is not None:
            views[0] = views[1] = views[0] | views[1]
            gall = I.canon(ops)
            y = offending(gall)
            if y is None: continue
            o = emit(('del', y), views[a]); views[0].add(o.id); views[1].add(o.id)
            f['long conflicts resolved'] += 1
            continue
        d = list(I.flatten(g))
        if d and rng.random() < 0.45: raw = ('del', rng.choice(d))
        else:
            i = rng.randrange(len(d) + 1)
            raw = ('ins', 'L%d' % len(ops), d[i-1] if i else S, d[i] if i < len(d) else E)
        o = emit(raw, views[a]); views[a].add(o.id)
    # final sync and resolution
    while True:
        y = offending(I.canon(ops))
        if y is None: break
        emit(('del', y), {o.id for o in ops})
    g = I.canon(ops)
    fl = I.flatten(g)
    dl = dead_lines(ops)
    # behind the horizon of anything the editors do next: both editors (now
    # synced) saw a delete of x, so every later op will
    X = dl
    gm = compact(X, g)
    gp = compact(policy(g, X), g)
    if I.flatten(gm) != fl: f['long FAIL flatten (max)'] += 1
    if I.flatten(gp) != fl: f['long FAIL flatten (policy)'] += 1
    live = len(fl)
    print('long n=%d live=%d dead=%d  uncompacted v+e=%d  max v+e=%d  policy v+e=%d (kept tombstones %d)' %
          (len(ops), live, len(dl), len(g[0]) + len(g[1]), len(gm[0]) + len(gm[1]),
           len(gp[0]) + len(gp[1]), len(gp[0]) - live), flush=True)


def sizes2(rng, f):
    # the wide-component stress (no spec run: too many ops to enumerate)
    for m in (4, 8, 16, 32):
        ops = stress(rng, m)
        X = dead_lines(ops)
        g = compact(X, I.canon(ops))
        g_nd = compact(X, I.canon(ops), dedupe=False)
        if I.flatten(g) != ('L0', 'L1'): f['stress FAIL flatten'] += 1
        gp = compact(policy(I.canon(ops), X), I.canon(ops))
        print('stress m=%d dead=%d edges uncompacted=%d compacted=%d (no dedupe %d) policy=%d+%d verts' %
              (m, len(X), len(I.canon(ops)[1]), len(g[1]), len(g_nd[1]), len(gp[1]), len(gp[0])))


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    f = Counter()
    worst, worstp = [0.0], [0.0]
    check(rng, int(sys.argv[2]), f, worst, worstp)
    if "--sizes" in sys.argv: sizes(rng, f); sizes2(rng, f)
    print('seed', sys.argv[1], dict(f), 'worst edges/(2*live+2) = %.2f' % worst[0],
          'policy: worst (verts+edges)/(live+open+1) = %.2f' % worstp[0])
