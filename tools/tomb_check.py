"""Tombstone spec: state = list of (line, alive). ins c u v may land anywhere strictly
between u and v in the tombstoned list (u, v present as live OR tombstone); del x marks x dead
(no-op if already dead; fails if x never inserted). Result = live projection.
Clean iff no zombie and all serial explanations give the same live list."""
import itertools, random, sys, lines_bruteforce as L, nd_check as N
from nd_stress import forked_history
from view_check import zombie
S, E = L.START, L.END
def step(op, st):
    if op[0] == 'ins':
        _, c, u, v = op
        ids = [x for x, _ in st]
        if c in ids: return []
        full = [S] + ids + [E]
        if u not in full or v not in full: return []
        i, j = full.index(u), full.index(v)
        if not i < j: return []
        return [st[:k] + [(c, True)] + st[k:] for k in range(i, j)]
    _, x = op
    if x not in [y for y, _ in st]: return []
    return [[(y, a and y != x) for y, a in st]]
def results(ops):
    out = set()
    for p in itertools.permutations(ops):
        if any(L.hb(p[j], p[i]) for i in range(len(p)) for j in range(i+1, len(p))): continue
        sts = [[]]
        for o in p:
            sts = [s2 for s in sts for s2 in step(o.raw, s)]
            if not sts: break
        out |= {tuple(y for y, a in s if a) for s in sts}
    return out
def denotes(ops):
    if zombie(ops): return None
    r = results(ops)
    return next(iter(r)) if len(r) == 1 else None
L.denotes = lambda ops: ({denotes(ops)} if denotes(ops) is not None else set())
N.denotes = lambda ops: ({denotes(ops)} if denotes(ops) is not None else set())
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); mism = 0; st = {'clean': 0, 'conflict': 0}
    for t in range(int(sys.argv[2])):
        ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 5))
        s, g = denotes(ops), L.graggle(ops)
        st['clean' if s is not None else 'conflict'] += 1
        if s != g:
            mism += 1
            if mism <= 3:
                print('MISMATCH tomb=', s, results(ops), 'graggle=', g)
                for o in ops: print('   ', o.id, o.raw, sorted(o.past))
    print('seed', sys.argv[1], 'mismatch', mism, st)
