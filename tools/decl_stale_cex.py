"""DeclS1 (C14 P5) as first stated is false; the span version survives.

Counterexample, under the current tombstone spec (tools/tomb_check.py). Take
lines a w w2 b and the declaration X = [a, b]. The change's past S (ops 0-5)
deletes w and w2, so X is contiguous in S's document [a, b]. Two unseen ops:
op 6 saw `a w w2 b` and inserts z between w and w2; op 7 saw z and deletes w2,
so the edge z -> w2 is dead too and w2 is no zombie. No unseen op deletes or
anchors on a or b, yet main is [a, z, b]. Every op is valid on its own clean
view, so the history is well formed.

The fix: the read set is the declaration's *span*, its lines plus every line,
live or dead, that S's graggle orders between its first and last line. In the
counterexample w and w2 are in the span, and op 6 anchors on them.

`check` brute-forces both versions on tombstone-spec histories
(`nd_stress.forked_history` with tomb_check's `denotes`): the original
statement must fail somewhere, and the span version must not.

The earlier tools/decl_stale_check.py built author views with the old
live-list spec, which cannot produce this pattern, so it found nothing.

Usage: python3 tools/decl_stale_cex.py [seed] [histories]
"""
import os, random, sys
BMIN, BMAX = int(os.environ.get("BMIN", 2)), int(os.environ.get("BMAX", 6))
EMIN, EMAX = int(os.environ.get("EMIN", 2)), int(os.environ.get("EMAX", 6))
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tomb_check as T  # installs the tombstone spec as `denotes`
import lines_bruteforce as L
from lines_bruteforce import Op, START, END
from nd_stress import forked_history


def counterexample():
    a = Op(0, ('ins', 'a', START, END), [])
    w = Op(1, ('ins', 'w', 'a', END), [0])
    w2 = Op(2, ('ins', 'w2', 'w', END), [0, 1])
    b = Op(3, ('ins', 'b', 'w2', END), [0, 1, 2])
    dw = Op(4, ('del', 'w'), [0, 1, 2, 3])
    dw2 = Op(5, ('del', 'w2'), [0, 1, 2, 3, 4])
    o = Op(6, ('ins', 'z', 'w', 'w2'), [0, 1, 2, 3])
    q = Op(7, ('del', 'w2'), [0, 1, 2, 3, 6])
    S = [a, w, w2, b, dw, dw2]
    H = S + [o, q]
    assert T.denotes(S) == ('a', 'b') and L.graggle(S) == ('a', 'b')
    assert T.denotes(H) == ('a', 'z', 'b') and L.graggle(H) == ('a', 'z', 'b')
    for p in H:  # well formed: every op valid on its clean view
        assert T.denotes([r for r in H if r.id in p.past]) is not None
    print('counterexample: S -> (a, b), H -> (a, z, b); no unseen op touches a or b')


def reach_fn(ops):
    adj = {}
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, d = o.raw
            adj.setdefault(u, set()).add(c)
            adj.setdefault(c, set()).add(d)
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


def touched(U, atoms):
    return any((p.raw[0] == 'del' and p.raw[1] in atoms) or
               (p.raw[0] == 'ins' and (p.raw[1] in atoms or p.raw[2] in atoms or p.raw[3] in atoms)) for p in U)


def block_ok(dA, X):
    idx = [k for k, v in enumerate(dA) if v in X]
    return len(idx) == len(X) and idx == list(range(idx[0], idx[0] + len(X))) and [dA[k] for k in idx] == X


def check(seed, n):
    rng = random.Random(seed)
    st = dict(checked=0, plain_untouched=0, plain_bad=0, span_untouched=0, span_bad=0)
    for _ in range(n):
        ops = forked_history(rng, base=rng.randrange(BMIN, BMAX), extra=rng.randrange(EMIN, EMAX))
        if not ops:
            continue
        o = rng.choice(ops)
        S_ids = set(o.past) | ({o.id} if rng.random() < 0.5 else set())
        S = [p for p in ops if p.id in S_ids]
        U = [p for p in ops if p.id not in S_ids]
        dS, dA = L.graggle(S), L.graggle(ops)
        if dS is None or dA is None or not dS:
            continue
        i = rng.randrange(len(dS)); j = rng.randrange(i, len(dS))
        X = list(dS[i:j + 1])
        reach = reach_fn(S)
        ins_S = {p.raw[1] for p in S if p.raw[0] == 'ins'}
        span = set(X) | {y for y in ins_S if y in reach(X[0]) and X[-1] in reach(y)}
        st['checked'] += 1
        if not touched(U, set(X)):
            st['plain_untouched'] += 1
            if not block_ok(dA, X):
                st['plain_bad'] += 1
        if not touched(U, span):
            st['span_untouched'] += 1
            if not block_ok(dA, X):
                st['span_bad'] += 1
    print(st)
    return st


if __name__ == '__main__':
    counterexample()
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    st = check(seed, n)
    sys.exit(1 if st['span_bad'] else 0)
