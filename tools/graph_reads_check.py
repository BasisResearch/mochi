#!/usr/bin/env python3
"""C15b brute force: build-graph read sets (docs/proof-plan-c15b.md).

Checked before the Lean proofs (Mochi/Impl/Agent/BuildGraph.lean):

(A) `importClosure g roots` (nodes numbered, Search.reach from each root, the
    root itself kept) is exactly the files reachable from a root by zero or
    more import edges (`mem_importClosure`).

(B) No missed staleness against main's graph (`graph_cover`). Files have
    import lists. The change sees graph gC (its own view); main after the
    landing has graph gM; U is the set of files some unseen landing wrote.
    A file nobody unseen wrote imports in gM what it imports in gC (Lake's
    imports are a function of the file). Then every file reachable from a
    root in gM that U wrote has some file of closure(gC, roots) in U, so the
    landing is flagged stale.

Mutants (each must fail, or the check is too weak):
  m1: closure without the roots themselves (TransGen only);
  m2: a file outside U may import something new on main.
"""
import random
import sys


def closure_impl(g, roots):
    """Mirror of BuildGraph.importClosure: number the nodes, adjacency by
    index, worklist reach from each root, plus the root."""
    nodes = []
    for a, bs in g:
        for x in [a] + bs:
            if x not in nodes:
                nodes.append(x)
    idx = {x: nodes.index(x) for x in nodes}
    adj = [[idx[b] for (a2, bs) in g if a2 == a for b in bs] for a in nodes]

    def reach(i):
        vis = [False] * len(nodes)
        work = list(adj[i])
        while work:
            v = work.pop(0)
            if v < len(vis) and not vis[v]:
                vis[v] = True
                work = adj[v] + work
        return [j for j in range(len(nodes)) if vis[j]]

    out = []
    for r in roots:
        out.append(r)
        if r in idx:
            out += [nodes[j] for j in reach(idx[r])]
    return out


def rtg(g, roots, refl=True):
    succ = {}
    for a, bs in g:
        succ.setdefault(a, []).extend(bs)
    seen = set(roots) if refl else set()
    work = list(roots)
    while work:
        x = work.pop()
        for y in succ.get(x, []):
            if y not in seen:
                seen.add(y)
                work.append(y)
    return seen


def rand_graph(rng, n, p):
    g = []
    for a in range(n):
        bs = [b for b in range(n) if b != a and rng.random() < p]
        if bs or rng.random() < 0.5:
            g.append((a, bs))
        # occasionally a duplicate entry for the same source
        if rng.random() < 0.05:
            g.append((a, [rng.randrange(n)]))
    return g


def as_map(g, n):
    m = {a: [] for a in range(n)}
    for a, bs in g:
        m[a] = m[a] + bs
    return m


def to_g(m):
    return [(a, bs) for a, bs in m.items()]


def check_A(rng, trials):
    bad = 0
    for _ in range(trials):
        n = rng.randint(1, 9)
        g = rand_graph(rng, n, rng.choice([0.1, 0.25, 0.5]))
        roots = [rng.randrange(n + 2) for _ in range(rng.randint(0, 3))]  # n, n+1: not in graph
        if set(closure_impl(g, roots)) != rtg(g, roots):
            bad += 1
    return bad


def check_B(rng, trials, mutant=None):
    """Returns (cases where a changed reachable file exists, misses)."""
    cases = miss = 0
    for _ in range(trials):
        n = rng.randint(2, 8)
        base = as_map(rand_graph(rng, n, 0.25), n)
        E = {f for f in range(n) if rng.random() < 0.3}   # change's own edits
        U = {f for f in range(n) if rng.random() < 0.3}   # unseen landings' edits
        gC = dict(base)
        for f in E:
            gC[f] = [b for b in range(n) if b != f and rng.random() < 0.3]
        gM = dict(gC)  # main: the change's files as it wrote them ...
        for f in U:    # ... and the unseen writes (a file in E and U: any merge)
            new = [b for b in range(n) if b != f and rng.random() < 0.3]
            gM[f] = new if f not in E or rng.random() < 0.5 else sorted(set(new) | set(gC[f]))
        if mutant == "m2":
            f = rng.randrange(n)
            if f not in U:
                gM[f] = gM[f] + [rng.randrange(n)]
        roots = [f for f in E] or [rng.randrange(n)]
        if mutant == "m1":
            cl = rtg(to_g(gC), roots, refl=False)  # TransGen only
        else:
            cl = set(closure_impl(to_g(gC), roots))
        reachM = rtg(to_g(gM), roots)
        if reachM & U:
            cases += 1
            if not (cl & U):
                miss += 1
    return cases, miss


def main():
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    ok = True
    for s in range(seeds):
        rng = random.Random(s)
        a = check_A(rng, trials)
        cases, miss = check_B(rng, trials)
        print(f"seed {s}: (A) {a} mismatches in {trials}; (B) {miss} misses in {cases} cases")
        ok &= a == 0 and miss == 0
    for m in ["m1", "m2"]:
        rng = random.Random(99)
        cases, miss = check_B(rng, trials, mutant=m)
        print(f"mutant {m}: {miss} misses in {cases} cases (must be > 0)")
        ok &= miss > 0
    print("OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
