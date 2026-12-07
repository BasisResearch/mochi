"""Intermediate claims for the proof of DeclS1Span (brute force).

L1: on an untouched span, every line H's graph orders strictly between X's
first line a and last line b (Reach_H a y and Reach_H y b) is in the span.
Checked with and without H clean.

Usage: python3 tools/decl_span_lemmas.py [seed] [histories]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import decl_span_check as D, lines_bruteforce as L


def run(seed, n, need_clean):
    rng = random.Random(seed); st = dict(cases=0, L1bad=0, L1Sbad=0)
    for _ in range(n):
        ops, sv = D.gen(rng)
        S = [o for o in ops if o.id in sv]; U = [o for o in ops if o.id not in sv]
        dS = L.graggle(S)
        if dS is None or not dS or not U:
            continue
        if need_clean and L.graggle(ops) is None:
            continue
        rS, rH = D.reach_fn(S), D.reach_fn(ops)
        insS = {o.raw[1] for o in S if o.raw[0] == 'ins'}
        insH = {o.raw[1] for o in ops if o.raw[0] == 'ins'}
        Uat = set().union(*(D.atoms(o) for o in U))
        for i in range(len(dS)):
            for j in range(i, len(dS)):
                X = list(dS[i:j + 1]); a, b = X[0], X[-1]
                sp = set(X) | {y for y in insS if y in rS(a) and b in rS(y)}
                if Uat & sp:
                    continue
                st['cases'] += 1
                between = {y for y in insH if y in rH(a) and b in rH(y)}
                if not between <= sp:
                    st['L1bad'] += 1
                    if not (between & insS) <= sp:
                        st['L1Sbad'] += 1
    print(seed, 'clean' if need_clean else 'any', st)


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    run(seed, n, False); run(seed, n, True)
