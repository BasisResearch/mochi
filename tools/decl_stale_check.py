"""Brute-force check of P5's core lemma before stating it in Lean (C14).

Declaration-level S1, on graggles. A change c saw the ops S (its causal past);
the ops U landed without c seeing them. A declaration of c's view is a
contiguous block X of the document S denotes. U *touches* X when one of its
ops deletes a line of X or anchors an insert on a line of X (up or down
context). Claim: if U does not touch X and S + U is clean, then X appears in
the document of S + U as the same contiguous block (same lines, same order,
nothing inserted inside), so the declaration reads the same on main.

Also checked: the claim fails without each half of `touches` (variants
`no-del`, `no-anchor`), so neither half is redundant.

Usage: python3 tools/decl_stale_check.py [seed] [histories] [variant]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from lines_bruteforce import random_history, graggle, START, END

def touches(U, X, variant):
    for o in U:
        if o.raw[0] == 'del':
            if variant != 'no-del' and o.raw[1] in X: return True
        else:
            _, c, u, d = o.raw
            if variant != 'no-anchor' and (u in X or d in X): return True
    return False

def contiguous_block(doc, X):
    idx = [i for i, v in enumerate(doc) if v in X]
    if len(idx) != len(X): return None
    if idx != list(range(idx[0], idx[0] + len(idx))): return None
    return tuple(doc[idx[0]:idx[0] + len(idx)])

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    variant = sys.argv[3] if len(sys.argv) > 3 else 'full'
    rng = random.Random(seed)
    stats = dict(checked=0, untouched=0, bad=0, skipped=0)
    for _ in range(n):
        ops = random_history(rng, n_agents=3, n_ops=rng.randrange(3, 9))
        if not ops: continue
        # c's past: a downward-closed set (an op's past plus itself, or a random op's past)
        o = rng.choice(ops)
        S_ids = set(o.past) | ({o.id} if rng.random() < 0.5 else set())
        S = [p for p in ops if p.id in S_ids]
        U = [p for p in ops if p.id not in S_ids]
        dS, dA = graggle(S), graggle(ops)
        if dS is None or dA is None or not dS:
            stats['skipped'] += 1; continue
        i = rng.randrange(len(dS)); j = rng.randrange(i, len(dS))
        X = set(dS[i:j + 1])
        stats['checked'] += 1
        if touches(U, X, variant): continue
        stats['untouched'] += 1
        if contiguous_block(dA, X) != tuple(dS[i:j + 1]):
            stats['bad'] += 1
            if stats['bad'] <= 3:
                print('COUNTEREXAMPLE block', dS[i:j + 1], 'in', dS, '-> main', dA)
                for p in ops: print('   ', p.id, p.raw, sorted(p.past), 'seen' if p.id in S_ids else 'UNSEEN')
    print(variant, stats)
    return stats['bad']

if __name__ == '__main__':
    bad = main()
    sys.exit(0 if (bad == 0) == ((sys.argv[3] if len(sys.argv) > 3 else 'full') == 'full') else 1)
