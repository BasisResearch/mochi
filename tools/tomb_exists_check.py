"""Brute-force checks behind `exec_exists` under the tombstone spec.

  E1  Running a history in its own (generation) order, placing each insert
      immediately after its up-context, never gets stuck: the up-context is
      always before the down-context. No cleanliness assumed.
  E2  Restricting that final state to an author's view (lines inserted in
      the view, flagged dead iff deleted in the view) is a run of the view,
      so its live projection is the view's document.
  E3  On a clean graggle, the live projection of the E1 run is the graggle.
  E4  (constraint graph) every hb-respecting order runs with some placement.

Usage: python3 tomb_exists_check.py SEED COUNT
"""
import itertools, random, sys
import lines_bruteforce as L
from nd_stress import forked_history
import tomb_check as T
S, E = L.START, L.END

def run_after_up(ops):
    st = []
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, v = o.raw
            full = [S] + [y for y, _ in st] + [E]
            if c in full or u not in full or v not in full: return None
            i, j = full.index(u), full.index(v)
            if not i < j: return None
            st = st[:i] + [(c, True)] + st[i:]
        else:
            x = o.raw[1]
            if x not in [y for y, _ in st]: return None
            st = [(y, a and y != x) for y, a in st]
    return st

def restrict(st, view):
    ins = {o.raw[1] for o in view if o.raw[0] == 'ins'}
    dels = {o.raw[1] for o in view if o.raw[0] == 'del'}
    return [(y, y not in dels) for y, _ in st if y in ins]

def runs_to(sched, target):
    sts = [[]]
    for o in sched:
        sts = [s2 for s in sts for s2 in T.step(o.raw, s)]
    return target in sts

def hb_orders(ops):
    for p in itertools.permutations(ops):
        if all(not L.hb(p[j], p[i]) for i in range(len(p)) for j in range(i + 1, len(p))):
            yield p

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    f = {'histories': 0, 'clean': 0, 'E1 stuck': 0, 'E2 fail': 0, 'E3 fail': 0, 'E4 stuck': 0}
    for t in range(int(sys.argv[2])):
        if t % 2:
            ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 6))
        else:
            ops = L.random_history(rng, n_agents=3, n_ops=rng.randrange(3, 8))
        f['histories'] += 1
        st = run_after_up(ops)
        if st is None:
            f['E1 stuck'] += 1
            if f['E1 stuck'] <= 3:
                for o in ops: print('   ', o.id, o.raw, sorted(o.past))
            continue
        for o in ops:
            view = [p for p in ops if p.id in o.past]
            r = restrict(st, view)
            if not runs_to(view, r): f['E2 fail'] += 1; break
            dv = T.denotes(view)
            if dv is not None and tuple(y for y, a in r if a) != dv: f['E2 fail'] += 1; break
        g = L.graggle(ops)
        if g is not None:
            f['clean'] += 1
            if tuple(y for y, a in st if a) != g: f['E3 fail'] += 1
        for p in hb_orders(ops):
            sts = [[]]
            for o in p:
                sts = [s2 for s in sts for s2 in T.step(o.raw, s)]
            if not sts: f['E4 stuck'] += 1; break
    print('seed', sys.argv[1], f)
