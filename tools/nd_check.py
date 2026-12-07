"""Spec: an insert ins c u d may land anywhere strictly between u and d (both present,
u before d); delete removes x (no-op if absent). Results = outputs of every hb-respecting
schedule and placement in which every op applies. Clean iff no zombie and |Results| = 1."""
import itertools, random, sys, lines_bruteforce as L
from view_check import zombie
START, END = L.START, L.END

def apply_nd(op, doc):
    if op[0] == 'ins':
        _, c, u, d = op
        if c in doc: return []
        full = [START] + doc + [END]
        if u not in full or d not in full: return []
        i, j = full.index(u), full.index(d)
        if not i < j: return []
        return [doc[:k] + [c] + doc[k:] for k in range(i, j)]   # full[k] .. insert after full index k
    _, x = op
    return [[y for y in doc if y != x]]

def results(ops):
    out = set()
    for p in itertools.permutations(ops):
        if any(L.hb(p[j], p[i]) for i in range(len(p)) for j in range(i+1, len(p))): continue
        states = [[]]
        for o in p:
            states = [s2 for s in states for s2 in apply_nd(o.raw, s)]
            if not states: break
        out |= {tuple(s) for s in states}
    return out

def denotes(ops):
    if zombie(ops): return set()
    r = results(ops)
    return r if len(r) == 1 else (r if len(r) > 1 else set())

L.denotes = lambda ops: (lambda r: r if len(r) == 1 else set())(denotes(ops))
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for seed in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3):
        rng = random.Random(seed); mism = 0; st = {'clean':0,'conflict':0}
        for t in range(int(sys.argv[3]) if len(sys.argv) > 3 else 2000):
            ops = L.random_history(rng, n_agents=3, n_ops=n)
            r = denotes(ops); g = L.graggle(ops)
            s = next(iter(r)) if len(r) == 1 else None
            st['clean' if s is not None else 'conflict'] += 1
            if s != g:
                mism += 1
                if mism <= 3:
                    print('MISMATCH spec=', s, 'results=', r, 'graggle=', g)
                    for o in ops: print('   ', o.id, o.raw, sorted(o.past))
        print('n', n, 'seed', seed, 'mismatch', mism, st)
