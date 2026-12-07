"""Brute-force checks behind `Lines/Incremental.lean` (Track 1).

Graph state G: vertices (inserted lines), edges (src, dst, creator), and
kills (edge, deleter): the deletes that killed each edge. An edge is dead iff
some kill names it. (Pijul labels a deleted edge by the change that deleted it.)

  apply ins c u v : c fresh, u and v vertices (or sentinels), add u->c, c->v.
  apply del x     : x a vertex; for every edge into x whose creator is in the
                    delete's past, record a kill by this delete.
  unapply o       : ins: drop c and the edges o created; del: drop o's kills.

  C1 commutation  every hb-respecting order folds successfully, to the same G
                  up to permutation of its lists.
  C2 adequacy     that G has vertices = inserted ops, edges = edges ops, kills =
                  {(e, q) : q deletes dst e, creator e in q.past}; so its dead
                  flags are Edge.dead ops.
  C3 transfer     flattening G (alive / zombie / reach as in the graggle) gives
                  the set-defined graggle, and the tombstone spec.
  C4 unrecord     for every hb-maximal o: unapply o (fold ops) = fold (ops - o).
  C5 why kills    with a bare dead flag instead of kills, unrecord of a delete
                  is not a function of (G, o): count histories where two G's
                  with equal flags need different results.

Usage: python3 incr_check.py SEED COUNT
"""
import itertools, random, sys
from collections import Counter
import lines_bruteforce as L
from nd_stress import forked_history
import tomb_check as T
S, E = L.START, L.END


def apply(o, g):
    verts, edges, kills = g
    if o.raw[0] == 'ins':
        _, c, u, v = o.raw
        if c in verts: return None
        if any(a not in (S, E) and a not in verts for a in (u, v)): return None
        return verts + [c], edges + [(u, c, o.id), (c, v, o.id)], kills
    x = o.raw[1]
    if x not in verts: return None
    return verts, edges, kills + [(e, o.id) for e in edges if e[1] == x and e[2] in o.past]


def unapply(o, g):
    verts, edges, kills = g
    if o.raw[0] == 'ins':
        return ([v for v in verts if v != o.raw[1]], [e for e in edges if e[2] != o.id],
                [k for k in kills if k[0][2] != o.id])
    return verts, edges, [k for k in kills if k[1] != o.id]


def build(sched):
    g = ([], [], [])
    for o in sched:
        g = apply(o, g)
        if g is None: return None
    return g


def norm(g):
    return tuple(Counter(x) for x in g)


def canon(ops):
    byid = {o.id: o for o in ops}
    verts = [o.raw[1] for o in ops if o.raw[0] == 'ins']
    edges = [e for o in ops if o.raw[0] == 'ins' for e in [(o.raw[2], o.raw[1], o.id), (o.raw[1], o.raw[3], o.id)]]
    kills = [(e, q.id) for q in ops if q.raw[0] == 'del' for e in edges
             if e[1] == q.raw[1] and L.hb(byid[e[2]], q)]
    return verts, edges, kills


def flatten(g):
    """The graggle's flattening computed from G alone."""
    verts, edges, kills = g
    dead = {k[0] for k in kills}
    status = {}
    for v in verts:
        inc = [e for e in edges if e[1] == v]
        al = [e for e in inc if e not in dead]
        status[v] = 'alive' if len(al) == len(inc) else ('dead' if not al else 'zombie')
    if 'zombie' in status.values(): return None
    adj = {}
    for s, t, _ in edges: adj.setdefault(s, set()).add(t)
    def reach(a):
        seen, st = set(), [a]
        while st:
            for y in adj.get(st.pop(), ()):
                if y not in seen: seen.add(y); st.append(y)
        return seen
    R = {v: reach(v) for v in verts}
    live = [v for v in verts if status[v] == 'alive']
    if any(a in R[a] for a in live): return None
    if any((b in R[a]) == (a in R[b]) for a, b in itertools.combinations(live, 2)): return None
    return tuple(sorted(live, key=lambda v: -len([w for w in live if w in R[v]])))


def hb_orders(ops, cap=400):
    n = 0
    for p in itertools.permutations(ops):
        if all(not L.hb(p[j], p[i]) for i in range(len(p)) for j in range(i + 1, len(p))):
            yield p
            n += 1
            if n >= cap: return


def flags(g):
    verts, edges, kills = g
    dead = {k[0] for k in kills}
    return Counter(verts), Counter((e, e in dead) for e in edges)


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    f = Counter()
    for t in range(int(sys.argv[2])):
        if t % 2:
            ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 6))
        else:
            ops = L.random_history(rng, n_agents=3, n_ops=rng.randrange(3, 8))
        f['histories'] += 1
        c = norm(canon(ops))
        if build(ops) != canon(ops): f['C2 history order not exact'] += 1
        for p in hb_orders(ops):
            f['orders'] += 1
            g = build(p)
            if g is None: f['C1 stuck'] += 1; continue
            if norm(g) != c: f['C1/C2 fail'] += 1
        g = build(ops)
        if g is None: continue
        gr, sp = L.graggle(ops), T.denotes(ops)
        if flatten(g) != gr: f['C3 vs graggle fail'] += 1
        if flatten(g) != sp: f['C3 vs spec fail'] += 1
        if sp is not None: f['clean'] += 1
        for o in ops:
            if any(L.hb(o, p) for p in ops): continue
            f['maximal'] += 1
            rest = [p for p in ops if p is not o]
            if norm(unapply(o, g)) != norm(canon(rest)): f['C4 fail'] += 1
            for p in hb_orders(rest, cap=20):
                g2 = build(p)
                if g2 is None or norm(unapply(o, g)) != norm(g2): f['C4 fail (order)'] += 1
            # C5: same op shape but a second identical concurrent delete
            if o.raw[0] == 'del':
                twin = L.Op(max(p.id for p in ops) + 1, o.raw, o.past)
                g_twin = build(list(ops) + [twin])
                if g_twin and flags(g_twin) == flags(g) and \
                        flags(unapply(twin, g_twin)) != flags(unapply(o, g)):
                    f['C5 flag-only unrecord ambiguous'] += 1
    print('seed', sys.argv[1], dict(f))
