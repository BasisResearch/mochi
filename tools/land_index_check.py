"""Brute-force evidence for the indexed landing engine
(spec/Mochi/Impl/LandingIndexed.lean) against the list engine
(spec/Mochi/Impl/Landing.lean, mirrored by land_check.Engine).

The indexed engine keeps
  changes : id -> change                     (store index)
  mainSet                                    (membership of main)
  writers : path -> number of landed changes writing it
  info    : landed id -> (P, C, rank)        P = {id} + causal past (a set),
                                             C = path -> #changes in P writing it
  log     : version -> entry (op, main, mainSet, content, writers)
and decides Stale as: some read path p has writers[p] != K[p], where K counts
writers of p in the causal past of the change. A change with one dependency
reuses that dependency's (P, C); a merge absorbs the other dependencies by a
depth-first walk that stops at nodes already in P.

Checks on random op sequences run on both engines:
  1. same success/error on every op, and the same store, main, content and
     log (op, main) afterwards;
  2. cost: every map operation is counted. A landing costs at most
       K0 * (1 + |deps| + |reads| + |writes| + sum over absorbed x of
             (1 + |deps x| + |writes x|))
     map operations, where the absorbed changes are those in the causal past
     that the first dependency's P lacks (none for a single dependency);
     submit and restore cost at most K0.
  3. history independence: on a long linear history (each change depends on
     the previous one), the cost of every landing is the same function of
     its own sizes, whatever the history length.
Mutations: --mutate last_writer (decide Stale from a per-path last writer
only) and --mutate no_absorb (ignore the other dependencies of a merge) must
be caught.

Usage: python3 land_index_check.py SEED N [--mutate NAME]
"""
import random, sys
import land_check as L

K0 = 9
MUT = None


class Ops:
    def __init__(self):
        self.n = 0

    def t(self, k=1):
        self.n += k


class Indexed:
    def __init__(self, gate):
        self.changes = {}
        self.store = []          # ghost, for the abstraction only
        self.main = []           # ghost
        self.main_set = set()
        self.content = {p: frozenset() for p in range(L.NPATHS)}
        self.writers = {}
        self.last = {}           # mutation only
        self.info = {}
        self.log = {0: ('init', [], frozenset(), self.content, {}, {})}
        self.gate = gate
        self.ops = Ops()

    def version(self):
        return len(self.log)

    def submit(self, c):
        self.ops.t()
        if c['id'] in self.changes:
            return 'dup'
        self.ops.t(2)
        self.changes[c['id']] = c
        self.store = self.store + [c]
        self.log[len(self.log)] = (('submit', c['id']), self.main, self.main_set, self.content,
                                   self.writers, self.last)
        return None

    def absorb(self, x, P, C):
        self.ops.t()
        if x in P:
            return P, C, 0
        self.ops.t()
        cx = self.changes[x]
        n = 1
        for y in cx['deps']:
            P, C, k = self.absorb(y, P, C)
            n += k
        self.ops.t()
        P = P | {x}
        for p in set(cx['writes']):
            self.ops.t(2)
            C = dict(C)
            C[p] = C.get(p, 0) + 1
        return P, C, n

    def land(self, cid, expect):
        if expect is not None and expect != self.version():
            return 'cas'
        self.ops.t()
        if cid not in self.changes:
            return 'missing'
        c = self.changes[cid]
        self.ops.t()
        if cid in self.main_set:
            return 'landed'
        for d in c['deps']:
            self.ops.t()
            if d not in self.main_set:
                return 'deps'
        absorbed = 0
        if c['deps']:
            self.ops.t()
            P, C, _ = self.info[c['deps'][0]]
            if MUT != 'no_absorb':
                for d in c['deps'][1:]:
                    P, C, k = self.absorb(d, P, C)
                    absorbed += k
        else:
            P, C = frozenset(), {}
        st = False
        for p in c['reads']:
            self.ops.t(2)
            if MUT == 'last_writer':
                w = self.last.get(p)
                if w is not None and w not in P and w != cid:
                    st = True
            elif self.writers.get(p, 0) != C.get(p, 0):
                st = True
        new = dict(self.content)
        for p, x in c['writes'].items():
            new[p] = new[p] | {x}
        self.ops.t(1 + len(c['writes']))      # backend add, one clean per write
        kf = any(not L.clean(new[p]) for p in c['writes'])
        self.ops.t()                          # gate
        if not self.gate(self.store, self.main, self.main + [cid]):
            return 'gate'
        fs = set()
        if st:
            fs.add('stale')
        if kf:
            fs.add('conflicted')
        if not fs:
            fs.add('clean')
        W = dict(self.writers)
        last = dict(self.last)
        C2 = dict(C)
        for p in set(c['writes']):
            self.ops.t(4)
            W[p] = W.get(p, 0) + 1
            C2[p] = C2.get(p, 0) + 1
            last[p] = cid
        self.ops.t(4)
        rank = self.info[cid][2] if cid in self.info else len(self.log)
        self.info[cid] = (P | {cid}, C2, rank)
        self.main = self.main + [cid]
        self.main_set = self.main_set | {cid}
        self.writers, self.last, self.content = W, last, new
        self.log[len(self.log)] = (('land', cid, frozenset(fs)), self.main, self.main_set, new, W, last)
        self.last_cost_bound = 1 + len(c['deps']) + len(c['reads']) + len(c['writes'])
        self.absorbed = absorbed
        return None

    def restore(self, k, expect):
        if expect is not None and expect != self.version():
            return 'cas'
        self.ops.t()
        if not (0 <= k < len(self.log)):
            return 'range'
        _, m, ms, v, W, last = self.log[k]
        self.ops.t()
        if not self.gate(self.store, self.main, m):
            return 'gate'
        self.ops.t()
        self.main, self.main_set, self.content, self.writers, self.last = m, ms, v, W, last
        self.log[len(self.log)] = (('restore', k), m, ms, v, W, last)
        return None

    def undo(self, expect):
        if len(self.log) < 2:
            return 'nothing'
        return self.restore(len(self.log) - 2, expect)


def absorbed_size(e, c):
    """sum over changes in past(c) missing from P(first dep) of 1+|deps|+|writes|"""
    if not c['deps']:
        return 0
    first = L.in_past(e.store, c['deps'][0]) | {c['deps'][0]}
    allp = L.in_past(e.store, c['id'])
    return sum(1 + len(e.changes[x]['deps']) + len(e.changes[x]['writes'])
               for x in allp - first)


def run(rng, steps=24):
    pol = dict(pinned=[p for p in range(L.NPATHS) if rng.random() < 0.3],
               approved=[p for p in range(L.NPATHS) if rng.random() < 0.3])
    gate = L.repo_gate(pol, True) if rng.random() < 0.5 else (lambda s, m, m2: True)
    a, b = L.Engine(gate), Indexed(gate)
    for _ in range(steps):
        r = rng.random()
        ver = a.version() if rng.random() < 0.9 else a.version() + 1
        before = b.ops.n
        if r < 0.35:
            cid = rng.randrange(10)
            c = L.rand_change(rng, cid, [x['id'] for x in a.store])
            ea, eb = a.submit(c), b.submit(c)
            kind = 'small'
        elif r < 0.8:
            cand = [x['id'] for x in a.store if x['id'] not in a.main]
            cid = rng.choice(cand) if cand and rng.random() < 0.9 else rng.randrange(10)
            c = b.changes.get(cid)
            bound = absorbed_size(b, c) if c and all(d in b.main_set for d in c['deps']) else 0
            ea, eb = a.land(cid, ver), b.land(cid, ver)
            kind = 'land'
        elif r < 0.92:
            k = rng.randrange(len(a.log) + 1)
            ea, eb = a.restore(k, ver), b.restore(k, ver)
            kind = 'small'
        else:
            ea, eb = a.undo(ver), b.undo(ver)
            kind = 'small'
        assert ea == eb, ('result', ea, eb)
        assert a.store == b.store and a.main == b.main and a.content == b.content, 'state'
        assert [x[0] for x in a.log] == [b.log[i][0] for i in range(len(b.log))], 'log ops'
        assert [x[1] for x in a.log] == [b.log[i][1] for i in range(len(b.log))], 'log mains'
        cost = b.ops.n - before
        if kind == 'small':
            assert cost <= K0, ('cost', cost)
        elif eb is None:
            assert b.absorbed <= bound or MUT == 'no_absorb'
            assert cost <= K0 * (b.last_cost_bound + bound), ('cost land', cost, b.last_cost_bound, bound)


def linear(n):
    """Long linear history: per-landing cost depends only on the change."""
    b = Indexed(lambda s, m, m2: True)
    costs = set()
    for i in range(n):
        c = dict(id=i, deps=[i - 1] if i else [], reads=[0, 1], writes={i % L.NPATHS: i % 3})
        b.submit(c)
        before = b.ops.n
        assert b.land(i, None) is None
        if i:
            costs.add(b.ops.n - before)
    assert len(costs) == 1, costs
    return costs.pop()


def main():
    global MUT
    seed, n = int(sys.argv[1]), int(sys.argv[2])
    if '--mutate' in sys.argv:
        MUT = sys.argv[sys.argv.index('--mutate') + 1]
    rng = random.Random(seed)
    fails = 0
    for i in range(n):
        try:
            run(rng)
        except AssertionError as ex:
            fails += 1
            if fails <= 3:
                print('FAIL', i, ex)
    lc = linear(3000)
    print(f'seed {seed}: {n} runs, {fails} failures; linear history of 3000: every landing costs {lc} map ops')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
