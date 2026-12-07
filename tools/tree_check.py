"""Trees: brute-force the spec against the Pijul-style representation.

Ops (each carries `past`, as in Lines; an inode is named by the id of its mk):
  ('mk', parent, name, kind)   parent = 'R' (root) or an inode id
  ('mv', f, parent, name)
  ('rm', f)

SPEC.  State = map inode -> (parent, name, alive), with tombstones.
  mk/mv set f -> (parent, name, alive); rm marks f dead (keeps its place).
  A schedule is any hb-respecting order.  Clean iff every schedule gives the same
  live tree AND that tree is a tree: every live entry reaches the root through live
  entries (no orphan in a removed directory, no cycle) and names are unique per dir.

REP (Pijul style).  Every op on f leaves a candidate for f: mk/mv a (parent, name)
  edge, rm a tombstone.  A candidate is dead iff a later op on f saw it.
  Conflicts: zombie file (alive tombstone + alive edge), parallel renames (two
  alive edges with different targets), zombie dir (alive edge into a dir with no
  alive edge), duplicate names, cycles (a dir reaches itself along alive edges).

Variants (for the report): --refuse  sequential steps refuse to break the tree;
  --nodedup  identical concurrent renames count as parallel renames (no dedup);
  --pijulrm  rm kills edges instead of leaving a tombstone candidate.
"""
import itertools, random, sys

R = 'R'
NAMES = ['a', 'b']

class Op:
    def __init__(s, oid, raw, past): s.id, s.raw, s.past = oid, raw, frozenset(past)
    def __repr__(s): return '%d:%s past=%s' % (s.id, s.raw, sorted(s.past))
def hb(a, b): return a.id in b.past
def inode(o): return o.id if o.raw[0] == 'mk' else o.raw[1]
def effect(o):
    r = o.raw
    if r[0] == 'mk': return (r[1], r[2])
    if r[0] == 'mv': return (r[2], r[3])
    return None

# ---------------- spec ----------------
def live(state): return frozenset((f, p, n) for f, (p, n, a) in state.items() if a)

def is_tree(t):
    par = {f: p for f, p, n in t}
    names = [(p, n) for f, p, n in t]
    if len(names) != len(set(names)): return False
    for f in par:
        seen, x = set(), f
        while x != R:
            if x in seen or x not in par: return False
            seen.add(x); x = par[x]
    return True

def step(o, st, refuse=False):
    st = dict(st); f = inode(o); e = effect(o)
    if e is None:
        if f in st: p, n, _ = st[f]; st[f] = (p, n, False)
    else:
        st[f] = (e[0], e[1], True)
    if refuse and not is_tree(live(st)): return None
    return st

def schedules(ops):
    for p in itertools.permutations(ops):
        if all(not hb(p[j], p[i]) for i in range(len(p)) for j in range(i + 1, len(p))):
            yield p

def results(ops, refuse=False):
    out = set()
    for p in schedules(ops):
        st = {}
        for o in p:
            st = step(o, st, refuse)
            if st is None: break
        if st is not None: out.add(live(st))
    return out

def spec(ops, refuse=False):
    r = results(ops, refuse)
    if len(r) != 1: return None
    t = next(iter(r))
    return t if is_tree(t) else None

# ---------------- representation ----------------
def rep(ops, dedup=True, pijulrm=False):
    alive = {}   # inode -> list of alive targets (None = tombstone)
    removed = set()
    for o in ops:
        f = inode(o)
        if pijulrm and o.raw[0] == 'rm':
            removed.add(f); continue
        dead = any(inode(q) == f and hb(o, q) for q in ops)
        if not dead: alive.setdefault(f, []).append(effect(o))
    t = {}
    for f, xs in alive.items():
        if pijulrm and f in removed and xs: return None          # zombie file
        if None in xs and any(x is not None for x in xs): return None   # zombie file
        locs = [x for x in xs if x is not None]
        if len(set(locs) if dedup else locs) > 1: return None    # parallel renames
        if locs: t[f] = locs[0]
    for f, (p, n) in t.items():
        if p != R and p not in t: return None                    # zombie dir / orphan
    if len(set(t.values())) != len(t): return None               # duplicate names
    for f in t:                                                  # cycle
        x, k = t[f][0], 0
        while x != R and k <= len(t):
            if x == f: return None
            x = t[x][0]; k += 1
    return frozenset((f, p, n) for f, (p, n) in t.items())

# ---------------- histories ----------------
def valid_ops(t, oid, kinds):
    """All ops valid on clean tree t (set of (f, p, n))."""
    par = {f: (p, n) for f, p, n in t}
    used = {(p, n) for f, p, n in t}
    dirs = [R] + [f for f in par if kinds[f] == 'd']
    def under(x, f):  # x is f or a descendant of f
        while x != R:
            if x == f: return True
            x = par[x][0]
        return False
    out = []
    for p in dirs:
        for n in NAMES:
            if (p, n) not in used:
                out.append(('mk', p, n, 'd')); out.append(('mk', p, n, 'f'))
                for f in par:
                    if not under(p, f): out.append(('mv', f, p, n))
    for f in par:
        if not any(q[0] == f for q in par.values()): out.append(('rm', f))
    return out

def forked_history(rng, base=3, n_agents=3, extra=4):
    ops, kinds, nid = [], {}, 0
    def add(raw, past):
        nonlocal nid
        o = Op(nid, raw, past); ops.append(o)
        if raw[0] == 'mk': kinds[nid] = raw[3]
        nid += 1; return o
    seen = set()
    for _ in range(base):
        t = spec([o for o in ops if o.id in seen])
        o = add(rng.choice(valid_ops(t, nid, kinds)), set(seen)); seen.add(o.id)
    views = [set(seen) for _ in range(n_agents)]
    for _ in range(extra):
        a = rng.randrange(n_agents)
        if rng.random() < 0.3: views[a] |= views[rng.randrange(n_agents)]
        t = spec([o for o in ops if o.id in views[a]])
        if t is None: continue
        o = add(rng.choice(valid_ops(t, nid, kinds)), set(views[a])); views[a].add(o.id)
    return ops

def classify(ops):
    """Which spec clause fails (for statistics)."""
    r = results(ops)
    if len(r) != 1: return 'nondet'
    return 'clean' if is_tree(next(iter(r))) else 'not-a-tree'

if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    flags = [a for a in sys.argv[1:] if a.startswith('--')]
    seed, n = int(args[0]), int(args[1])
    rng = random.Random(seed); mism = 0; st = {}
    for _ in range(n):
        ops = forked_history(rng, base=rng.randrange(1, 5), extra=rng.randrange(1, 5))
        s = spec(ops, refuse='--refuse' in flags)
        g = rep(ops, dedup='--nodedup' not in flags, pijulrm='--pijulrm' in flags)
        c = classify(ops); st[c] = st.get(c, 0) + 1
        if s != g:
            mism += 1
            if mism <= 3:
                print('MISMATCH spec=', s and sorted(s), 'rep=', g and sorted(g), 'results=', [sorted(x) for x in results(ops)])
                for o in ops: print('   ', o)
    print('seed', seed, 'flags', flags, 'mismatch', mism, st)
