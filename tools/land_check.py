"""Brute-force evidence for m1-land, mirroring spec/Mochi/Spec/Landing.lean
(Level B plus the T11 op log) and spec/Mochi/Impl/Landing.lean (the engine).

Model. Paths are small ints. A change has an id, deps, reads, and one write
(path, value) per written path. The test kind is a multi-value register:
the view of a path is the *set* of values written to it by landed changes,
and it is clean iff it has at most one value. Facts are a function of
content: a path whose view is a single value v is a declaration named after
the path, a theorem iff v is even, with axioms given by the bits of v // 2
over AXES. Conflicted or empty paths have no declaration.

Spec side (naive, recomputed from scratch every step):
  landed, content, InPast (fixpoint closure over the store), Stale,
  Conflicted, FlagsOK, the gated LStep (submit / land / restore), and the
  facts gates P1-P3.
Impl side (what the Lean engine does): cached past sets per landed change,
  incremental content per log entry, flags computed from the cache, CAS by
  version (= log length), restore/undo reading the log entry's snapshot.

Checks, at every step of random runs:
  1. the engine succeeds iff the spec step is enabled (with the CAS version
     right), and then abs(engine') is exactly the spec successor state;
  2. recorded flags are the spec's FlagsOK flags;
  3. the past cache equals the InPast closure, and every log entry's content
     snapshot equals the from-scratch content of its main;
  4. undo right after any successful op (run on a copy with an open gate)
     restores main and content to their values before the op;
  5. the log and the store only ever extend (prefix order);
  6. P1, P2, P3 hold between every earlier and every later state of a run
     of the gated system (the invariants), with P3 in its strengthened form
     (the surviving declaration must still be a theorem). The original P3 is
     not transitive (theorem -> def -> deleted): `weak_counterexample` on
     facts, and `weak_gated_run`, a 7-op gated engine run that loses a
     theorem with every step passing the original gate. Random runs with
     the original gate count further violations (rare: the loss needs a
     def and a theorem at one path, joined by restores).

Mutations (--mutate NAME) break one engine rule each; the checks must catch
every one.

Usage: python3 land_check.py SEED N [--mutate NAME]
"""
import random, sys, copy

SORRY, PROPEXT, MYAX = 'sorryAx', 'propext', 'myAxiom'
AXES = [SORRY, PROPEXT, MYAX]
STD = ['propext', 'Quot.sound', 'Classical.choice']
NPATHS = 4

MUTATE = None
MUTATIONS = ['shallow_past', 'stale_by_main', 'conflict_before', 'no_gate',
             'restore_content_stale', 'restore_no_gate']


# ---------- spec ----------

def landed(store, main):
    return [c for c in store if c['id'] in main]


def content(store, main):
    v = {p: set() for p in range(NPATHS)}
    for c in landed(store, main):
        for p, x in c['writes'].items():
            v[p].add(x)
    return {p: frozenset(s) for p, s in v.items()}


def clean(view):
    return len(view) <= 1


def in_past(store, a):
    """{d | InPast store a d}: least fixpoint."""
    res = set()
    frontier = {a}
    seen = set()
    while frontier:
        x = frontier.pop()
        if x in seen:
            continue
        seen.add(x)
        for c in store:
            if c['id'] == x:
                for d in c['deps']:
                    res.add(d)
                    frontier.add(d)
    return res


def stale(store, main, c):
    past = in_past(store, c['id'])
    return any(c2['id'] not in past and c2['id'] != c['id'] and
               any(p in c2['writes'] for p in c['reads'])
               for c2 in landed(store, main))


def conflicted(store, main, c):
    v = content(store, main + [c['id']])
    return any(not clean(v[p]) for p in c['writes'])


def spec_flags(store, main, c):
    s, k = stale(store, main, c), conflicted(store, main, c)
    fs = set()
    if s:
        fs.add('stale')
    if k:
        fs.add('conflicted')
    if not s and not k:
        fs.add('clean')
    return fs


# ---------- facts and gates ----------

def facts(view):
    out = []
    for p in range(NPATHS):
        if len(view[p]) == 1:
            (v,) = view[p]
            axs = [AXES[i] for i in range(3) if (v // 2) >> i & 1]
            out.append(dict(name=p, stmt=v % 3, axioms=axs, thm=(v % 2 == 0)))
    return out


def pinned_stable(pol, a, b):
    return all(any(d2['name'] == n and d2['stmt'] == d['stmt'] for d2 in b) or n in pol['approved']
               for n in pol['pinned'] for d in a if d['name'] == n)


def axiom_conserving(pol, a, b):
    return all(any(d['name'] == d2['name'] and ax in d['axioms'] for d in a) or
               (ax in STD and ax != SORRY) or d2['name'] in pol['approved']
               for d2 in b for ax in d2['axioms'])


def no_silent_loss(pol, a, b, strong):
    return all(any(d2['name'] == d['name'] and (d2['thm'] or not strong) and SORRY not in d2['axioms']
                   for d2 in b) or d['name'] in pol['approved']
               for d in a if d['thm'] and SORRY not in d['axioms'])


def proof_gate(pol, a, b, strong):
    return pinned_stable(pol, a, b) and axiom_conserving(pol, a, b) and no_silent_loss(pol, a, b, strong)


def repo_gate(pol, strong):
    def g(store, main, main2):
        return proof_gate(pol, facts(content(store, main)), facts(content(store, main2)), strong)
    return g


# ---------- engine (mirrors Impl/Landing.lean) ----------

class Engine:
    def __init__(self, gate):
        self.store = []
        self.main = []
        self.past = []          # assoc list, newest first
        self.content = {p: frozenset() for p in range(NPATHS)}
        self.log = [('init', [], self.content)]
        self.gate = gate

    def version(self):
        return len(self.log)

    def lookup_past(self, i):
        for j, ps in self.past:
            if j == i:
                return ps
        return None

    def submit(self, c):
        if c['id'] in [x['id'] for x in self.store]:
            return 'dup'
        self.store = self.store + [c]
        self.log = self.log + [(('submit', c['id']), self.main, self.content)]
        return None

    def land(self, cid, expect):
        if expect is not None and expect != self.version():
            return 'cas'
        cs = [x for x in self.store if x['id'] == cid]
        if not cs:
            return 'missing'
        c = cs[0]
        if cid in self.main:
            return 'landed'
        if not all(d in self.main for d in c['deps']):
            return 'deps'
        past = set()
        for d in c['deps']:
            past.add(d)
            if MUTATE != 'shallow_past':
                past |= self.lookup_past(d)
        st = any(c2['id'] not in past and c2['id'] != cid and
                 any(p in c2['writes'] for p in c['reads'])
                 for c2 in landed(self.store, self.main))
        if MUTATE == 'stale_by_main':
            st = any(c2['id'] != cid and any(p in c2['writes'] for p in c['reads'])
                     for c2 in landed(self.store, self.main) if c2['id'] not in c['deps'])
        new = dict(self.content)
        for p, x in c['writes'].items():
            new[p] = new[p] | {x}
        if MUTATE == 'conflict_before':
            kf = any(not clean(self.content[p]) for p in c['writes'])
        else:
            kf = any(not clean(new[p]) for p in c['writes'])
        main2 = self.main + [cid]
        if MUTATE != 'no_gate' and not self.gate(self.store, self.main, main2):
            return 'gate'
        fs = set()
        if st:
            fs.add('stale')
        if kf:
            fs.add('conflicted')
        if not fs:
            fs.add('clean')
        self.past = [(cid, past)] + self.past
        self.main = main2
        self.content = new
        self.log = self.log + [(('land', cid, frozenset(fs)), main2, new)]
        return None

    def restore(self, k, expect):
        if expect is not None and expect != self.version():
            return 'cas'
        if not (0 <= k < len(self.log)):
            return 'range'
        _, m, v = self.log[k]
        if MUTATE == 'restore_content_stale':
            v = self.content
        if MUTATE != 'restore_no_gate' and not self.gate(self.store, self.main, m):
            return 'gate'
        self.main = m
        self.content = v
        self.log = self.log + [(('restore', k), m, v)]
        return None

    def undo(self, expect):
        if len(self.log) < 2:
            return 'nothing'
        return self.restore(len(self.log) - 2, expect)


# ---------- spec step (enabledness and successor) ----------

def spec_land(store, main, cid, gate):
    cs = [x for x in store if x['id'] == cid]
    if not cs:
        return None
    c = cs[0]
    if cid in main or not all(d in main for d in c['deps']):
        return None
    if not gate(store, main, main + [cid]):
        return None
    return main + [cid], spec_flags(store, main, c)


# ---------- random runs ----------

def rand_change(rng, cid, ids):
    deps = [i for i in ids if rng.random() < 0.5]
    if ids and rng.random() < 0.5:
        deps = [ids[-1]]         # chains, so transitive pasts matter
    if rng.random() < 0.1:
        deps.append(cid + 100)   # a dep that may never exist
    reads = [p for p in range(NPATHS) if rng.random() < 0.4]
    writes = {p: rng.randrange(16) for p in range(NPATHS) if rng.random() < 0.4}
    return dict(id=cid, deps=deps, reads=reads, writes=writes)


def check_run(rng, strong, steps=20, pr=(0.35, 0.75, 0.9)):
    pol = dict(pinned=[p for p in range(NPATHS) if rng.random() < 0.5],
               approved=[p for p in range(NPATHS) if rng.random() < 0.15])
    gate = repo_gate(pol, strong)
    e = Engine(gate)
    hist = [facts(content([], []))]
    weak_viol = None
    for _ in range(steps):
        old_store, old_main, old_log = list(e.store), list(e.main), list(e.log)
        r = rng.random()
        x = rng.random()
        ver = e.version() if x < 0.75 else None if x < 0.9 else e.version() + rng.choice([-1, 1])
        if r < pr[0]:
            cid = rng.randrange(8)
            c = rand_change(rng, cid, [x['id'] for x in e.store])
            err = e.submit(c)
            ok_spec = cid not in [x['id'] for x in old_store]
            assert (err is None) == ok_spec, ('submit', err)
            if err is None:
                assert e.store == old_store + [c] and e.main == old_main
                assert e.log[-1][0] == ('submit', cid)
        elif r < pr[1]:
            cand = [x['id'] for x in e.store if x['id'] not in e.main]
            cid = rng.choice(cand) if cand and rng.random() < 0.85 else rng.randrange(8)
            err = e.land(cid, ver)
            sp = spec_land(old_store, old_main, cid, gate) if ver in (None, len(old_log)) else None
            assert (err is None) == (sp is not None), ('land', err, sp)
            if err is None:
                m2, fs = sp
                assert e.main == m2, 'land main'
                assert e.log[-1][0] == ('land', cid, frozenset(fs)), ('flags', e.log[-1][0], fs)
        elif r < pr[2]:
            k = rng.randrange(len(e.log) + 1)
            err = e.restore(k, ver)
            en = (ver in (None, len(old_log)) and k < len(old_log) and
                  gate(old_store, old_main, old_log[k][1]))
            assert (err is None) == en, ('restore', err)
            if err is None:
                assert e.main == old_log[k][1] and e.log[-1][0] == ('restore', k)
        else:
            err = e.undo(ver)
            en = (ver in (None, len(old_log)) and len(old_log) >= 2 and
                  gate(old_store, old_main, old_log[-2][1]))
            assert (err is None) == en, ('undo', err)
            if err is None:
                assert e.main == old_log[-2][1] and e.log[-1][0] == ('restore', len(old_log) - 2)
        if err is None:
            # 5. prefixes
            assert e.store[:len(old_store)] == old_store and e.log[:len(old_log)] == old_log
            assert len(e.log) == len(old_log) + 1
        else:
            assert e.store == old_store and e.main == old_main and e.log == old_log
        # 3. caches
        for i, ps in e.past:
            assert ps == in_past(e.store, i), 'past cache'
        for _, m, v in e.log:
            assert v == content(e.store, m), 'log snapshot'
        assert e.content == content(e.store, e.main) and e.log[-1][1] == e.main
        # 4. undo restores (on a copy, with an open gate so it always runs)
        if err is None:
            u = copy.copy(e)
            u.gate = lambda *a: True
            assert u.undo(None) is None
            assert u.main == old_main and u.content == content(old_store, old_main), 'undo'
        # 6. invariants, from every earlier state of the run
        f = facts(e.content)
        for f0 in hist:
            assert pinned_stable(pol, f0, f), 'P1 invariant'
            assert axiom_conserving(pol, f0, f), 'P2 invariant'
            if strong:
                assert no_silent_loss(pol, f0, f, True), 'P3 invariant'
            elif not no_silent_loss(pol, f0, f, False) and weak_viol is None:
                weak_viol = [x[0] for x in e.log]
        hist.append(f)
    return weak_viol


def weak_counterexample():
    """theorem T proved -> T a def -> T gone; each step passes the original P3."""
    pol = dict(pinned=[], approved=[])
    a = [dict(name=0, stmt=0, axioms=[], thm=True)]
    b = [dict(name=0, stmt=0, axioms=[], thm=False)]
    c = []
    assert no_silent_loss(pol, a, b, False) and no_silent_loss(pol, b, c, False)
    assert not no_silent_loss(pol, a, c, False)
    assert not no_silent_loss(pol, a, b, True)


def weak_gated_run():
    """The same loss on a gated run of the engine under the original P3:
    land a def at path 0, restore to empty, land a theorem at path 0, restore
    to the def, restore to empty. Every step passes the gate; the theorem is
    gone and nothing approved it."""
    pol = dict(pinned=[], approved=[])
    e = Engine(repo_gate(pol, False))
    hist = [facts(e.content)]
    for op in [lambda: e.submit(dict(id=1, deps=[], reads=[], writes={0: 1})),
               lambda: e.land(1, None), lambda: e.restore(0, None),
               lambda: e.submit(dict(id=2, deps=[], reads=[], writes={0: 0})),
               lambda: e.land(2, None), lambda: e.restore(2, None),
               lambda: e.restore(0, None)]:
        assert op() is None
        hist.append(facts(e.content))
    assert not no_silent_loss(pol, hist[5], hist[-1], False)
    # under the strengthened P3 the theorem -> def step is refused
    e = Engine(repo_gate(pol, True))
    for op in [lambda: e.submit(dict(id=1, deps=[], reads=[], writes={0: 1})),
               lambda: e.land(1, None), lambda: e.restore(0, None),
               lambda: e.submit(dict(id=2, deps=[], reads=[], writes={0: 0})),
               lambda: e.land(2, None)]:
        assert op() is None
    assert e.restore(2, None) == 'gate'


def main():
    global MUTATE
    seed, n = int(sys.argv[1]), int(sys.argv[2])
    if '--mutate' in sys.argv:
        MUTATE = sys.argv[sys.argv.index('--mutate') + 1]
        assert MUTATE in MUTATIONS, f'unknown mutation {MUTATE}; one of {MUTATIONS}'
    rng = random.Random(seed)
    weak_counterexample()
    weak_gated_run()
    fails, weak = 0, 0
    example = None
    for i in range(n):
        try:
            # facts start from an empty repo; seed the run with a few landings
            # so there are theorems to lose
            check_run(rng, True)
            w = check_run(rng, False, 40, (0.25, 0.55, 0.85))
            if w is not None:
                weak += 1
                example = example or w
        except AssertionError as ex:
            fails += 1
            if fails <= 3:
                print('FAIL', i, ex)
    print(f'seed {seed}: {n} runs x2, {fails} failures; '
          f'original-P3 invariant violated in {weak} gated runs')
    if example:
        print('  e.g. op log', example)
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
