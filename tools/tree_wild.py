"""Random histories that ignore ValidOn (any op, any downward-closed past).
The iff should need only that hb is a strict order and ids are unique."""
import random, sys, tree_check as T
def wild(rng, n):
    ops = []
    for i in range(n):
        past = set()
        for o in ops:
            if rng.random() < 0.4: past |= {o.id} | o.past
        ins = [o.id for o in ops if o.raw[0] == 'mk'] or [0]
        k = rng.random()
        if k < 0.4: raw = ('mk', rng.choice([T.R] + ins), rng.choice(T.NAMES), 'd')
        elif k < 0.8: raw = ('mv', rng.choice(ins), rng.choice([T.R] + ins), rng.choice(T.NAMES))
        else: raw = ('rm', rng.choice(ins))
        ops.append(T.Op(i, raw, past))
    return ops
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); mism = 0; st = {}
    for _ in range(int(sys.argv[2])):
        ops = wild(rng, rng.randrange(1, 7))
        s, g = T.spec(ops), T.rep(ops); c = T.classify(ops); st[c] = st.get(c, 0) + 1
        if s != g:
            mism += 1
            if mism <= 3: print('MISMATCH', s, g, ops)
    print('wild seed', sys.argv[1], 'mismatch', mism, st)
