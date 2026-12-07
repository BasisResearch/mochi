"""Brute-force evidence for Track 3 (Level D), mirroring spec/Mochi/Store/*.lean.

1. Lines as a Level A kind. `render ops` is the set-defined graggle
   (vertices, edges with creators, deleter records). Checks: render is
   order-blind, every op is reflected, and `Denotes (render ops) d` agrees with
   the list graggle (lines_bruteforce.graggle) and the tombstone spec
   (tomb_check.denotes) on forked histories.
2. Pushout. Graggles ordered by inclusion of vertices, edges and deleters
   (so dead flags are monotone). For two downward-closed sub-histories P1, P2
   with base P1 & P2: render(P1 | P2) = render P1 \\/ render P2,
   render(P1 & P2) = render P1 /\\ render P2, and the union is the least upper
   bound (checked against renders of random op sets and random graggles over
   the same universe), so any pushout equals the union.
3. Store. Changes (one op per path per change), landed in random
   dependency-respecting orders. snap(c) = join of parents' snaps, joined with
   render(c's ops); head = join(head, snap c). Checks head = render(landed ops)
   and snap(c) = render(ops of c's causal past) at every path, and the cost
   bound: edges(snap c) - edges(snap first parent) has at most
   |edges(c)| + |edges(other parents' ops not in the first parent's)| elements.
   Also checks flatten(head) = tombstone spec of the landed ops.

Usage: python3 store_check.py SEED N
"""
import random, sys, itertools
import lines_bruteforce as L
import tomb_check as T
from nd_stress import forked_history

S, E = L.START, L.END


def key(o):
    return (o.id, o.raw, o.past)


# ---------- 1. the set-defined graggle ----------

def render(ops):
    V, Ed, D = set(), set(), set()
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, d = o.raw
            V.add(c)
            Ed.add((u, c, key(o)))
            Ed.add((c, d, key(o)))
        else:
            D.add((o.raw[1], key(o)))
    return (frozenset(V), frozenset(Ed), frozenset(D))


def name_of(ops):
    return {o.id: o.raw[1] for o in ops if o.raw[0] == 'ins'}


def dead(G, e, names):
    V, Ed, D = G
    _, dst, cr = e
    if dst in (S, E):
        return False
    # creator key: (id, raw, past); q saw creator iff creator id in q.past
    return any(x == dst and cr[0] in q[2] for (x, q) in D)


def denotes(G):
    """The unique d with Denotes G d, or None."""
    V, Ed, D = G
    inc = {v: [e for e in Ed if e[1] == v] for v in V}
    for v in V:
        ds = [dead(G, e, None) for e in inc[v]]
        if any(ds) and not all(ds):
            return None
    alive = [v for v in V if not any(dead(G, e, None) for e in inc[v])]
    adj = {}
    for (s, t, _) in Ed:
        adj.setdefault(s, set()).add(t)

    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in adj.get(x, ()):
                if y not in seen:
                    seen.add(y); st.append(y)
        return seen
    R = {v: reach(v) for v in alive}
    for a in alive:
        if a in R[a]:
            return None
    for a, b in itertools.combinations(alive, 2):
        if (b in R[a]) == (a in R[b]):
            return None
    return tuple(sorted(alive, key=lambda v: -len([w for w in alive if w in R[v]])))


def reflected(G, o):
    V, Ed, D = G
    if o.raw[0] == 'ins':
        _, c, u, d = o.raw
        return c in V and (u, c, key(o)) in Ed and (c, d, key(o)) in Ed
    return (o.raw[1], key(o)) in D


# ---------- 2. the inclusion category ----------

def hom(G, H):
    return G[0] <= H[0] and G[1] <= H[1] and G[2] <= H[2]


def join(G, H):
    return (G[0] | H[0], G[1] | H[1], G[2] | H[2])


def meet(G, H):
    return (G[0] & H[0], G[1] & H[1], G[2] & H[2])


def is_pushout(G0, G1, G2, P, Ks):
    if not (hom(G1, P) and hom(G2, P)):
        return False
    return all(hom(P, K) for K in Ks if hom(G1, K) and hom(G2, K))


def down_close(ops, chosen):
    ids = set(chosen)
    for o in ops:
        if o.id in ids:
            ids |= set(o.past)
    return [o for o in ops if o.id in ids]


def random_graggle(rng, U):
    V, Ed, D = U
    pick = lambda s: frozenset(x for x in s if rng.random() < 0.5)
    return (pick(V), pick(Ed), pick(D))


def dead_monotone(G, H):
    return all(not dead(G, e, None) or dead(H, e, None) for e in G[1])


# ---------- 3. the store ----------

def store_run(rng, hists):
    """hists: path -> ops. Change i makes op i at each path that has one."""
    n = max(len(h) for h in hists.values())
    deps = []
    for i in range(n):
        ds = set()
        for h in hists.values():
            if i < len(h):
                ds |= set(h[i].past)
        deps.append(sorted(ds))
    ops_of = lambda i, p: [hists[p][i]] if i < len(hists[p]) else []
    empty = (frozenset(), frozenset(), frozenset())
    snap, head, landed = {}, {p: empty for p in hists}, []
    # random dependency-respecting landing order of a random prefix-closed set
    pending = list(range(n))
    rng.shuffle(pending)
    bad = 0
    while pending:
        ready = [i for i in pending if all(d in landed for d in deps[i])]
        if not ready or rng.random() < 0.05:
            break
        c = rng.choice(ready); pending.remove(c)
        snap[c] = {}
        for p in hists:
            m = empty
            for d in deps[c]:
                m = join(m, snap[d][p])
            snap[c][p] = join(m, render(ops_of(c, p)))
            head[p] = join(head[p], snap[c][p])
        landed.append(c)
        # closure of c
        clo, st = {c}, [c]
        while st:
            x = st.pop()
            for d in deps[x]:
                if d not in clo:
                    clo.add(d); st.append(d)
        for p in hists:
            if snap[c][p] != render([o for i in clo for o in ops_of(i, p)]):
                bad += 1; print('SNAP MISMATCH', c, p)
            if head[p] != render([o for i in landed for o in ops_of(i, p)]):
                bad += 1; print('HEAD MISMATCH', c, p)
            # cost: relative to the first parent
            if deps[c]:
                d1 = deps[c][0]
                A = snap[d1][p]
                touched = snap[c][p][1] - A[1]
                cl1 = closure(deps, d1)
                Bops = [o for d in deps[c][1:] for i in sorted(closure(deps, d)) for o in ops_of(i, p)
                        if i not in cl1]
                bound = 2 * sum(1 for o in ops_of(c, p) if o.raw[0] == 'ins') + \
                    2 * sum(1 for o in Bops if o.raw[0] == 'ins')
                if len(touched) > bound:
                    bad += 1; print('COST', len(touched), bound)
            # the head's flattening is the tombstone spec of the landed ops
            lops = [o for i in landed for o in ops_of(i, p)]
            if denotes(head[p]) != T.denotes(lops):
                bad += 1; print('FLATTEN MISMATCH', denotes(head[p]), T.denotes(lops))
    return bad, len(landed)


def closure(deps, c):
    clo, st = {c}, [c]
    while st:
        x = st.pop()
        for d in deps[x]:
            if d not in clo:
                clo.add(d); st.append(d)
    return clo


def main(seed, n):
    rng = random.Random(seed)
    bad = 0
    stats = {'clean': 0, 'conflict': 0, 'pushouts': 0, 'K': 0, 'landings': 0}
    for t in range(n):
        ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 5))
        G = render(ops)
        # 1. order blindness, conservation, Denotes = list graggle = spec
        sh = list(ops); rng.shuffle(sh)
        if render(sh) != G or render(ops + ops[:2]) != G:
            bad += 1; print('RENDER_PERM FAIL')
        if not all(reflected(G, o) for o in ops):
            bad += 1; print('CONSERVE FAIL')
        d = denotes(G)
        if d != L.graggle(ops) or d != T.denotes(ops):
            bad += 1; print('DENOTES MISMATCH', d, L.graggle(ops), T.denotes(ops))
        stats['clean' if d is not None else 'conflict'] += 1
        # 2. pushout of two downward-closed sub-histories over their meet
        P1 = down_close(ops, [o.id for o in ops if rng.random() < 0.4])
        P2 = down_close(ops, [o.id for o in ops if rng.random() < 0.4])
        i1, i2 = {o.id for o in P1}, {o.id for o in P2}
        base = [o for o in ops if o.id in i1 and o.id in i2]
        U = [o for o in ops if o.id in i1 or o.id in i2]
        G0, G1, G2, GU = render(base), render(P1), render(P2), render(U)
        if not (hom(G0, G1) and hom(G0, G2)):
            bad += 1; print('BASE HOM FAIL')
        if GU != join(G1, G2):
            bad += 1; print('UNION != JOIN')
        if G0 != meet(G1, G2):
            bad += 1; print('BASE != MEET')
        if not (dead_monotone(G1, GU) and dead_monotone(G0, G1)):
            bad += 1; print('DEAD NOT MONOTONE')
        Ks = [render([o for o in ops if rng.random() < 0.6]) for _ in range(6)]
        Ks += [random_graggle(rng, G) for _ in range(6)]
        Ks += [join(GU, random_graggle(rng, G)) for _ in range(3)]
        stats['K'] += len(Ks)
        if not is_pushout(G0, G1, G2, GU, Ks):
            bad += 1; print('UNION NOT PUSHOUT')
        # uniqueness: every candidate that is a pushout (against the candidates
        # themselves and Ks) is the union
        cands = Ks + [GU, G]
        for P in cands:
            if is_pushout(G0, G1, G2, P, cands + [GU]) and P != GU:
                bad += 1; print('SECOND PUSHOUT')
        stats['pushouts'] += 1
        # 3. the store: two paths, histories built independently
        hb_ = forked_history(rng, base=rng.randrange(1, 3), extra=rng.randrange(1, 4))
        b, k = store_run(rng, {'a': ops, 'b': hb_})
        bad += b; stats['landings'] += k
    print('seed', seed, 'bad', bad, stats)
    return bad


if __name__ == '__main__':
    sys.exit(1 if main(int(sys.argv[1]), int(sys.argv[2])) else 0)
