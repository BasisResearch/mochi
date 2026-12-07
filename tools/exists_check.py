"""Brute-force checks behind `exec_exists` (docs/proof-plan-lines.md, L4).

Constraint graph on ops: hb edges, plus o -> q when o = ins u v, q = del x with
x in {u, v}, and q concurrent with o. Claims checked on every history:

  C1  clean graggle  =>  the constraint graph is acyclic;
  C2  the whole graggle (dead lines included) is acyclic (no clean needed);
  C3  clean graggle  =>  every topological order of the constraint graph runs
      when each insert is placed by a fixed topological order of the graggle,
      and its result is the graggle's flattening.

Usage: python3 exists_check.py SEED COUNT
"""
import itertools, random, sys
import lines_bruteforce as L, nd_check as N
from nd_stress import forked_history
START, END = L.START, L.END

def concurrent(a, b): return not L.hb(a, b) and not L.hb(b, a)

def constraint_edges(ops):
    E = set()
    for a in ops:
        for b in ops:
            if L.hb(a, b): E.add((a.id, b.id))
    for o in ops:
        if o.raw[0] != 'ins': continue
        _, c, u, v = o.raw
        for q in ops:
            if q.raw[0] == 'del' and q.raw[1] in (u, v) and concurrent(o, q):
                E.add((o.id, q.id))
    return E

def topo(nodes, E):
    """A topological order, or None if there is a cycle."""
    indeg = {n: 0 for n in nodes}
    for a, b in E: indeg[b] += 1
    out, ready = [], sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        n = ready.pop(0); out.append(n)
        for a, b in sorted(E):
            if a == n:
                indeg[b] -= 1
                if indeg[b] == 0: ready.append(b)
    return out if len(out) == len(nodes) else None

def all_topos(nodes, E, cap=200):
    res = []
    def go(pre, rest):
        if len(res) >= cap: return
        if not rest: res.append(list(pre)); return
        for n in sorted(rest):
            if all(not (a in rest and b == n) for a, b in E):
                go(pre + [n], rest - {n})
    go([], frozenset(nodes)); return res

def graggle_edges(ops):
    E = set()
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, v = o.raw; E |= {(u, c), (c, v)}
    return E

def run_placed(sched, rank):
    """Run, putting each insert at its rank position among present lines."""
    doc = []
    for o in sched:
        if o.raw[0] == 'ins':
            _, c, u, v = o.raw
            full = [START] + doc + [END]
            if c in doc or u not in full or v not in full: return None
            i, j = full.index(u), full.index(v)
            if not i < j: return None
            k = sum(1 for y in doc if rank[y] < rank[c])
            if not (i <= k < j): return None
            doc = doc[:k] + [c] + doc[k:]
        else:
            doc = [y for y in doc if y != o.raw[1]]
    return tuple(doc)

def check(ops, f):
    g = L.graggle(ops)
    GE = graggle_edges(ops)
    verts = {START, END} | {x for e in GE for x in e}
    gt = topo(verts, GE)
    if gt is None: f['C2 graggle cyclic'] += 1
    if g is None: return
    f['clean'] += 1
    byid = {o.id: o for o in ops}
    CE = constraint_edges(ops)
    if topo([o.id for o in ops], CE) is None:
        f['C1 cyclic'] += 1
        if f['C1 cyclic'] <= 3:
            print('C1 CYCLE, graggle =', g)
            for o in ops: print('   ', o.id, o.raw, sorted(o.past))
        return
    if gt is None: return
    rank = {x: i for i, x in enumerate(gt)}
    for t in all_topos([o.id for o in ops], CE):
        r = run_placed([byid[i] for i in t], rank)
        if r != g:
            f['C3 fail'] += 1
            if f['C3 fail'] <= 3:
                print('C3 FAIL', t, r, g)
                for o in ops: print('   ', o.id, o.raw, sorted(o.past))
            break

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    f = {'clean': 0, 'C1 cyclic': 0, 'C2 graggle cyclic': 0, 'C3 fail': 0}
    for t in range(int(sys.argv[2])):
        if t % 2:
            ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 6))
        else:
            ops = L.random_history(rng, n_agents=3, n_ops=rng.randrange(3, 8))
        check(ops, f)
    print('seed', sys.argv[1], f)
