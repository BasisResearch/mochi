"""Targeted brute force for DeclS1Span (C14 P5, spec/Mochi/Impl/Agent/DeclS1.lean).

The generator aims at the shape of the DeclS1 counterexample
(tools/decl_stale_cex.py) at larger sizes:

* one agent writes a base document of B lines;
* the change's agent C mostly deletes lines (dead lines inside blocks);
* unseen agents U1.. insert between adjacent lines of their own (older) views,
  often right next to lines C deletes, and delete neighbours of their inserts;
* agents occasionally merge each other's views.

Author views are denoted with the graggle model (`lines_bruteforce.graggle`),
which equals the tombstone spec on well-formed histories (Lean:
`graggle_iff_spec`), so histories of 20+ ops stay cheap.

S is C's final view (downward closed), H all ops, X a random block of S's
document. For each case it checks:
  plain: no op outside S deletes or anchors on a line of X -> X is a block of main;
  span:  the same for every line of X's span (lines S's graggle orders between
         X's first and last line, live or dead) -> X is a block of main.
`plain` should fail somewhere (the generator hits the shape); `span` must not.

Usage: python3 tools/decl_span_check.py [seed] [histories]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import lines_bruteforce as L
from lines_bruteforce import Op, START, END


def gen(rng):
    ops = []
    def mk(raw, past):
        o = Op(len(ops), raw, past); ops.append(o); return o
    doc, seen = [], set()
    for _ in range(rng.randrange(3, 9)):
        i = rng.randrange(len(doc) + 1)
        u = doc[i - 1] if i else START
        v = doc[i] if i < len(doc) else END
        o = mk(('ins', 'L%d' % len(ops), u, v), set(seen))
        seen.add(o.id); doc.insert(i, o.raw[1])
    n_ag = rng.randrange(2, 4)  # agent 0 is the change C
    views = [set(seen) for _ in range(n_ag)]
    for _ in range(rng.randrange(4, 15)):
        a = rng.randrange(n_ag)
        if rng.random() < 0.15:
            b = rng.randrange(n_ag)
            if b != 0 or rng.random() < 0.3:  # rarely let U see C
                views[a] |= views[b]
        view = [o for o in ops if o.id in views[a]]
        d = L.graggle(view)
        if d is None:
            continue
        d = list(d)
        pdel = 0.7 if a == 0 else 0.35
        if d and rng.random() < pdel:
            raw = ('del', rng.choice(d))
        else:
            i = rng.randrange(len(d) + 1)
            raw = ('ins', 'L%d' % len(ops), d[i - 1] if i else START, d[i] if i < len(d) else END)
        o = mk(raw, set(views[a])); views[a].add(o.id)
        # an unseen agent sometimes deletes a neighbour of its own insert
        if a != 0 and raw[0] == 'ins' and rng.random() < 0.5:
            nb = [x for x in (raw[2], raw[3]) if x not in (START, END)]
            if nb:
                o2 = mk(('del', rng.choice(nb)), set(views[a])); views[a].add(o2.id)
    return ops, views[0]


def reach_fn(ops):
    adj = {}
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, v = o.raw
            adj.setdefault(u, set()).add(c); adj.setdefault(c, set()).add(v)
    memo = {}
    def reach(x):
        if x not in memo:
            seen, st = set(), [x]
            while st:
                y = st.pop()
                for z in adj.get(y, ()):
                    if z not in seen:
                        seen.add(z); st.append(z)
            memo[x] = seen
        return memo[x]
    return reach


def atoms(o):
    return {o.raw[1]} if o.raw[0] == 'del' else {o.raw[1], o.raw[2], o.raw[3]}


def block_ok(dA, X):
    idx = [k for k, v in enumerate(dA) if v in X]
    return len(idx) == len(X) and idx == list(range(idx[0], idx[0] + len(X))) and [dA[k] for k in idx] == X


def main(seed, n):
    rng = random.Random(seed)
    st = dict(histories=0, cases=0, plain_untouched=0, plain_bad=0, span_untouched=0, span_bad=0,
              dead_in_span=0, max_ops=0)
    shown = 0
    for _ in range(n):
        ops, sv = gen(rng)
        S = [o for o in ops if o.id in sv]
        U = [o for o in ops if o.id not in sv]
        # well formed: every op's view is clean (inserts/deletes were made on it)
        dS, dA = L.graggle(S), L.graggle(ops)
        if dS is None or dA is None or not dS or not U:
            continue
        st['histories'] += 1; st['max_ops'] = max(st['max_ops'], len(ops))
        reach = reach_fn(S)
        ins_S = {o.raw[1] for o in S if o.raw[0] == 'ins'}
        Uat = set().union(*(atoms(o) for o in U))
        for i in range(len(dS)):
            for j in range(i, len(dS)):
                X = list(dS[i:j + 1])
                span = set(X) | {y for y in ins_S if y in reach(X[0]) and X[-1] in reach(y)}
                st['cases'] += 1
                if len(span) > len(X):
                    st['dead_in_span'] += 1
                ok = block_ok(dA, X)
                if not (Uat & set(X)):
                    st['plain_untouched'] += 1
                    st['plain_bad'] += not ok
                if not (Uat & span):
                    st['span_untouched'] += 1
                    if not ok:
                        st['span_bad'] += 1
                        if shown < 3:
                            shown += 1
                            print('SPAN COUNTEREXAMPLE X=', X, 'S doc', dS, 'main', dA)
                            for o in ops:
                                print('   ', o.id, o.raw, sorted(o.past), 'S' if o.id in sv else 'U')
    print('seed', seed, st)
    return st


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    sys.exit(1 if main(seed, n)['span_bad'] else 0)
