import itertools, random, sys, lines_bruteforce as L, nd_check as N
from nd_stress import forked_history
def lin_ext(ops):
    edges, verts = [], set()
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, d = o.raw; verts.add(c); edges += [(u, c), (c, d)]
    deleted = {o.raw[1] for o in ops if o.raw[0] == 'del'}
    adj = {}
    for s, t in edges: adj.setdefault(s, set()).add(t)
    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in adj.get(x, ()):
                if y not in seen: seen.add(y); st.append(y)
        return seen
    live = sorted(v for v in verts if v not in deleted)
    R = {v: reach(v) for v in live}
    out = set()
    for p in itertools.permutations(live):
        if all(p[i] not in R[p[j]] for i in range(len(p)) for j in range(i+1, len(p))):
            out.add(p)   # j after i must not reach i  (respects reach)
    return out
rng = random.Random(int(sys.argv[1])); bad = 0; zb = 0
for t in range(int(sys.argv[2])):
    ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 5))
    a, b = N.results(ops), lin_ext(ops)
    if a != b:
        if N.zombie(ops): zb += 1; continue
        bad += 1
        if bad <= 3:
            print('DIFF exec=', sorted(a), 'linext=', sorted(b))
            for o in ops: print('   ', o.id, o.raw, sorted(o.past))
print('seed', sys.argv[1], 'non-zombie mismatches', bad, 'zombie mismatches', zb)
