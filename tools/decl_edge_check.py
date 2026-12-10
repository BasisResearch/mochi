"""Brute force for C25 P1, DeclS1Edge (docs/proof-plan-c25.md).

DeclS1Span (spec/Mochi/Impl/Agent/DeclS1.lean) asks that no op outside S
deletes or anchors on a line of X's span. DeclS1Edge weakens that at the
block's two ends: an insert whose down anchor is X's first line, or whose up
anchor is X's last line, places its line outside X, so that anchor does not
count. Every other anchor and every delete still counts.

Same generator as tools/decl_span_check.py. For each history and block X it
checks, when the weakened hypothesis holds, that X is a block of main. It also
counts the cases the edge rule accepts and the span rule does not (so the
check is not vacuous), and runs mutants that widen the exception; each mutant
must fail somewhere.

Usage: python3 tools/decl_edge_check.py [seed] [histories]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import lines_bruteforce as L
from decl_span_check import gen, reach_fn, block_ok


def touch(o, a, b, rule):
    """The atoms an op touches, for a block with first line a and last line b."""
    if o.raw[0] == 'del':
        return {o.raw[1]}
    _, c, u, v = o.raw
    t = {c}
    if rule == 'span':
        return t | {u, v}
    if rule == 'edge':        # the C25 rule
        if u != b: t.add(u)
        if v != a: t.add(v)
    elif rule == 'any_end':   # mutant: any anchor on an end is free
        if u not in (a, b): t.add(u)
        if v not in (a, b): t.add(v)
    elif rule == 'flip':      # mutant: the wrong side of each end
        if u != a: t.add(u)
        if v != b: t.add(v)
    elif rule == 'no_down':   # mutant: down anchors never count
        t.add(u)
    return t


RULES = ('span', 'edge', 'any_end', 'flip', 'no_down')


def main(seed, n):
    rng = random.Random(seed)
    st = {'histories': 0, 'cases': 0, 'edge_only': 0}
    for r in RULES:
        st[r + '_untouched'] = 0; st[r + '_bad'] = 0
    shown = 0
    for _ in range(n):
        ops, sv = gen(rng)
        S = [o for o in ops if o.id in sv]
        U = [o for o in ops if o.id not in sv]
        dS, dA = L.graggle(S), L.graggle(ops)
        if dS is None or dA is None or not dS or not U:
            continue
        st['histories'] += 1
        reach = reach_fn(S)
        ins_S = {o.raw[1] for o in S if o.raw[0] == 'ins'}
        for i in range(len(dS)):
            for j in range(i, len(dS)):
                X = list(dS[i:j + 1])
                a, b = X[0], X[-1]
                span = set(X) | {y for y in ins_S if y in reach(a) and b in reach(y)}
                st['cases'] += 1
                ok = block_ok(dA, X)
                free = {}
                for r in RULES:
                    free[r] = not any(touch(o, a, b, r) & span for o in U)
                    if free[r]:
                        st[r + '_untouched'] += 1
                        st[r + '_bad'] += not ok
                if free['edge'] and not free['span']:
                    st['edge_only'] += 1
                if free['edge'] and not ok and shown < 3:
                    shown += 1
                    print('EDGE COUNTEREXAMPLE X=', X, 'S doc', dS, 'main', dA)
                    for o in ops:
                        print('   ', o.id, o.raw, sorted(o.past), 'S' if o.id in sv else 'U')
    print('seed', seed, st)
    return st


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    sys.exit(1 if main(seed, n)['edge_bad'] else 0)
