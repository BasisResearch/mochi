import itertools, random, sys, lines_bruteforce as L, nd_check as N
from nd_stress import forked_history
from conj_c import lin_ext
def reach_rel(ops):
    adj = {}
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, d = o.raw; adj.setdefault(u, set()).add(c); adj.setdefault(c, set()).add(d)
    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in adj.get(x, ()):
                if y not in seen: seen.add(y); st.append(y)
        return seen
    return reach
rng = random.Random(int(sys.argv[1])); f = {'L2 sound': 0, 'L4 exist': 0, 'L5 swap': 0}
for t in range(int(sys.argv[2])):
    ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 5))
    if N.zombie(ops): continue
    E, X = N.results(ops), lin_ext(ops)
    if not E <= X: f['L2 sound'] += 1
    if len(X) == 1 and E != X: f['L4 exist'] += 1
    R = reach_rel(ops)
    for d in E:
        for k in range(len(d) - 1):
            a, b = d[k], d[k+1]
            if b not in R(a) and a not in R(b):
                d2 = d[:k] + (b, a) + d[k+2:]
                if d2 not in E:
                    f['L5 swap'] += 1
                    if f['L5 swap'] <= 2:
                        print('SWAP FAIL', d, '->', d2, 'E=', E)
                        for o in ops: print('   ', o.id, o.raw, sorted(o.past))
print('seed', sys.argv[1], f)
