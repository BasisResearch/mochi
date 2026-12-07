"""Brute-force check of the lines kind before proving it in Lean.

Ops (Pijul style): ins c u d  (insert line c right after u; author saw d right after u)
                   del x      (idempotent)
Footprints (Loc): ('out',u) ('into',x) ('dead',x); x may be 'END'; u may be 'START'.
Checks:
 1. commute law on all small docs;
 2. graggle-clean  <=>  some valid schedule runs, and the outputs agree.
"""
import itertools, random, sys
START, END = 'S', 'E'

def apply(op, doc):
    if op[0] == 'ins':
        _, c, u, d = op
        if c in doc: return None
        if u == START: return [c] + doc
        if u not in doc: return None
        i = doc.index(u); return doc[:i+1] + [c] + doc[i+1:]
    _, x = op
    if x in doc:
        i = doc.index(x); return doc[:i] + doc[i+1:]
    return list(doc)

def fp(op):
    if op[0] == 'ins':
        _, c, u, d = op
        r = {('out', u), ('into', d), ('dead', d)}
        if u != START: r |= {('into', u), ('dead', u)}
        w = {('out', u), ('into', d), ('into', c)}
        return r, w
    _, x = op
    return {('into', x)}, {('dead', x)}

def clob(a, b): return bool(fp(a)[1] & fp(b)[0])

def check_commute(atoms):
    ops = []
    for c in atoms:
        for u in [START] + atoms:
            for d in atoms + [END]:
                ops.append(('ins', c, u, d))
    ops += [('del', x) for x in atoms]
    docs = []
    for k in range(len(atoms) + 1):
        docs += [list(p) for p in itertools.permutations(atoms, k)]
    bad = 0
    for a in ops:
        for b in ops:
            if clob(a, b) or clob(b, a): continue
            for doc in docs:
                ab = apply(a, doc); ab = apply(b, ab) if ab is not None else None
                ba = apply(b, doc); ba = apply(a, ba) if ba is not None else None
                if ab != ba:
                    bad += 1
                    if bad < 5: print('COMMUTE FAIL', a, b, doc, ab, ba)
    return bad

# ---- histories ----
class Op:
    def __init__(s, oid, raw, past): s.id, s.raw, s.past = oid, raw, frozenset(past)
def hb(a, b): return a.id in b.past

def run(sched):
    doc = []
    for o in sched:
        doc = apply(o.raw, doc)
        if doc is None: return None
    return doc

def valid(sched):
    for i in range(len(sched)):
        for j in range(i + 1, len(sched)):
            a, b = sched[i], sched[j]
            if hb(b, a): return False
            if not hb(a, b) and clob(a.raw, b.raw): return False
    return True

def denotes(ops):
    res = set()
    for p in itertools.permutations(ops):
        if valid(p):
            r = run(p)
            if r is not None: res.add(tuple(r))
    return res

def graggle(ops):
    """Pijul: vertices, edges labelled by the inserting op, deletion kills edges into x
    that the deleter saw. Returns flattened live lines or None for conflict."""
    edges = []  # (src, dst, creator)
    verts = {START, END}
    for o in ops:
        if o.raw[0] == 'ins':
            _, c, u, d = o.raw
            verts.add(c); edges.append((u, c, o)); edges.append((c, d, o))
    dels = [o for o in ops if o.raw[0] == 'del']
    def dead_edge(e):
        return any(o.raw[1] == e[1] and hb(e[2], o) for o in dels)
    status = {}
    for v in verts:
        if v == START: status[v] = 'alive'; continue
        inc = [e for e in edges if e[1] == v]
        if not inc: status[v] = 'alive'; continue
        al = [e for e in inc if not dead_edge(e)]
        status[v] = 'alive' if len(al) == len(inc) else ('dead' if not al else 'zombie')
    if 'zombie' in status.values(): return None
    adj = {v: set() for v in verts}
    for (s, t, _) in edges: adj[s].add(t)
    def reach(a):
        seen, st = set(), [a]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        return seen
    R = {v: reach(v) for v in verts}
    live = [v for v in verts if status[v] == 'alive' and v not in (START, END)]
    for a in live:
        if a in R[a]: return None
    for a, b in itertools.combinations(live, 2):
        if (b in R[a]) == (a in R[b]): return None
    lv = list(live); live.sort(key=lambda v: -len([w for w in lv if w in R[v]]))
    return tuple(live)

def random_history(rng, n_agents=3, n_ops=6):
    ops, seen = [], [set() for _ in range(n_agents)]
    nid = 0
    for _ in range(n_ops):
        a = rng.randrange(n_agents)
        if rng.random() < 0.4:  # sync from another agent
            b = rng.randrange(n_agents); seen[a] |= seen[b]
        local = [o for o in ops if o.id in seen[a]]
        dn = denotes(local)
        if len(dn) != 1: continue
        doc = list(next(iter(dn)))
        if doc and rng.random() < 0.35:
            raw = ('del', rng.choice(doc))
        else:
            i = rng.randrange(len(doc) + 1)
            u = doc[i-1] if i > 0 else START
            d = doc[i] if i < len(doc) else END
            raw = ('ins', 'L%d' % nid, u, d)
        o = Op(nid, raw, seen[a]); nid += 1
        ops.append(o); seen[a].add(o.id)
    return ops

if __name__ == '__main__':
    print('commute violations:', check_commute(['a', 'b', 'c']))
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    mism = 0; stats = {'clean': 0, 'conflict': 0}
    for t in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
        ops = random_history(rng)
        dn, g = denotes(ops), graggle(ops)
        assert len(dn) <= 1, ('NONUNIQUE', dn)
        s = next(iter(dn)) if dn else None
        stats['clean' if s is not None else 'conflict'] += 1
        if s != g:
            mism += 1
            if mism <= 5:
                print('MISMATCH serial=', s, 'graggle=', g)
                for o in ops: print('   ', o.id, o.raw, sorted(o.past))
    print('mismatches:', mism, stats)
