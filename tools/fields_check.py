"""Brute-force evidence for C15c (fields: typed merges for lean-toolchain and
lake-manifest.json), mirroring spec/Mochi/Fields/*.lean and docs/proof-plan-fields.md.

An op assigns one field: (id, key, val, past), where val is None for "remove
the field" and past is the set of op ids the author had seen. A history is
well formed when ids are distinct, every past entry is an earlier op, and past
is downward closed.

Checked on every well-formed history over a small universe (exhaustive), and
on random larger ones:

F1 render_perm      the view depends only on which ops there are
F2 conserve         every op is reflected in the view (live, or one side of a
                    field conflict)
F3 denotes_iff_spec the view denotes d iff every hb-respecting schedule runs
                    to d (the serial specification)
F4 denotes_unique   a clean view denotes one document
F5 value_local      the live ops at k are those of the ops at k alone
F6 conflict_keys    the conflicted keys are exactly the keys with two live ops
                    that disagree, and the other keys still denote their value
F7 disjoint_clean   clean + clean over disjoint key sets = clean, and the
                    document is the union
F8 render_append    the view of a concatenation is the pointwise union of the
                    views (what the Level D snapshot store needs)

and the three behaviours the task asks for:

B1 two agents bumping different dependencies merge cleanly
B2 the same dependency to different revisions conflicts on that field only
B3 the same dependency to the same revision merges cleanly

Usage: python3 fields_check.py [SEED] [N]
"""
import itertools
import random
import sys

# ---------- ops ----------
# An op is a tuple (id, key, val, past); past is a frozenset of ids.


def mk(i, key, val, past=()):
    return (i, key, val, frozenset(past))


def oid(o):
    return o[0]


def okey(o):
    return o[1]


def oval(o):
    return o[2]


def opast(o):
    return o[3]


def hb(a, b):
    """`a` happened before `b`: b's author had seen a."""
    return oid(a) in opast(b)


# ---------- the serial specification ----------

def run(l):
    """Run a schedule from the empty document. Returns a frozen dict."""
    d = {}
    for o in l:
        if oval(o) is None:
            d.pop(okey(o), None)
        else:
            d[okey(o)] = oval(o)
    return frozenset(d.items())


def respects(l):
    """No op in `l` is followed by one it had seen."""
    for i, o in enumerate(l):
        for p in l[i + 1:]:
            if hb(p, o):
                return False
    return True


def exec_results(ops):
    """Every document some hb-respecting schedule runs to."""
    out = set()
    for l in itertools.permutations(ops):
        if respects(l):
            out.add(run(l))
    return out


def spec_denotes(ops):
    """The document the serial specification denotes, or None (a conflict)."""
    r = exec_results(ops)
    return next(iter(r)) if len(r) == 1 else None


# Enumerating schedules is factorial, so the serial specification is only
# consulted on small op sets; the behaviours below are checked against it on a
# cut-down manifest and against the view on the real one.
SPEC_LIMIT = 8


def spec_or_skip(ops):
    return spec_denotes(ops) if len(ops) <= SPEC_LIMIT else 'skipped'


# ---------- the view ----------

def overwritten(ops, o):
    return any(okey(q) == okey(o) and oid(o) in opast(q) for q in ops)


def live_ops(ops, k):
    return [o for o in ops if okey(o) == k and not overwritten(ops, o)]


def keys_of(ops):
    return {okey(o) for o in ops}


def values_at(ops, k):
    return {oval(o) for o in live_ops(ops, k)}


def conflict_keys(ops):
    return {k for k in keys_of(ops) if len(values_at(ops, k)) > 1}


def view_denotes(ops):
    """The document the view denotes, or None when some field conflicts."""
    if conflict_keys(ops):
        return None
    d = {}
    for k in keys_of(ops):
        vs = values_at(ops, k)
        if vs:
            (v,) = tuple(vs)
            if v is not None:
                d[k] = v
    return frozenset(d.items())


def view(ops):
    """The view as comparable data: the writer and live relations."""
    writers = frozenset((okey(o), o) for o in ops)
    live = frozenset((okey(o), o) for o in ops if not overwritten(ops, o))
    return (writers, live)


def reflected(ops, o):
    """F2: `o` is visible in the view of `ops`: it is live at its key, or some
    live op at its key disagrees with it (so its key is a conflict that names
    both sides), or it was overwritten by an op that saw it."""
    if not overwritten(ops, o):
        return True
    return any(okey(q) == okey(o) and oid(o) in opast(q) for q in ops)


# ---------- histories ----------

def downward_closed(ops, past):
    """Every op in `past` has its own past inside `past`."""
    return all(opast(o) <= past for o in ops if oid(o) in past)


def histories(keys, vals, n):
    """Every well-formed history of at most `n` ops over `keys` x `vals`.

    Built by snoc: op `i` picks a key, a value, and a downward-closed subset of
    the earlier ids as its past.
    """
    frontier = [()]
    yield ()
    for i in range(n):
        nxt = []
        for ops in frontier:
            ids = [oid(o) for o in ops]
            for past in itertools.chain.from_iterable(
                    itertools.combinations(ids, r) for r in range(len(ids) + 1)):
                p = frozenset(past)
                if not downward_closed(ops, p):
                    continue
                for k in keys:
                    for v in vals:
                        new = ops + (mk(i, k, v, p),)
                        nxt.append(new)
                        yield new
        frontier = nxt


# ---------- the checks ----------

def check(ops, stats, rng=None):
    """Every statement, on one history. Returns the number of failures."""
    bad = 0
    ops = list(ops)
    runs = exec_results(ops)
    sd = next(iter(runs)) if len(runs) == 1 else None
    vd = view_denotes(ops)
    ks = keys_of(ops)

    # F3: the view denotes exactly what the serial specification does
    if sd != vd:
        print('F3 denotes_iff_spec: spec', sd, 'view', vd, 'ops', ops)
        bad += 1
    # F4: a clean view denotes one document
    if vd is not None and len(runs) != 1:
        print('F4 denotes_unique', ops)
        bad += 1

    # F1: the view is a function of the op set
    v0 = view(ops)
    perms = [tuple(reversed(ops))]
    if rng is not None:
        perms += [tuple(rng.sample(ops, len(ops))) for _ in range(2)]
    for l in perms:
        if view(list(l)) != v0:
            print('F1 render_perm', ops, l)
            bad += 1
            break

    # F2: every op is reflected
    for o in ops:
        if not reflected(ops, o):
            print('F2 conserve', o, ops)
            bad += 1

    # F2', clean_applies: on a clean view every op's assignment is the value of
    # its field, unless a writer of that field that saw it replaced it. This is
    # the non-vacuous form of conservation.
    if vd is not None:
        doc = dict(vd)
        for o in ops:
            applied = doc.get(okey(o)) == oval(o)
            superseded = any(okey(q) == okey(o) and oid(o) in opast(q) for q in ops)
            if not (applied or superseded):
                print("F2' clean_applies", o, ops)
                bad += 1

    # F5: a field's live ops come from the ops at that field alone
    for k in ks:
        at_k = [o for o in ops if okey(o) == k]
        if set(live_ops(ops, k)) != set(live_ops(at_k, k)):
            print('F5 value_local', k, ops)
            bad += 1

    # F6: the conflicted keys are exactly the disagreeing ones, and dropping
    # them leaves every other key's value unchanged
    ck = conflict_keys(ops)
    for k in ks:
        two = any(oval(a) != oval(b) for a in live_ops(ops, k) for b in live_ops(ops, k))
        if two != (k in ck):
            print('F6 conflict_keys', k, ops)
            bad += 1
    rest = [o for o in ops if okey(o) not in ck]
    rd = view_denotes(rest)
    if rd is None:
        print('F6 rest not clean', ops)
        bad += 1
    else:
        for k in ks - ck:
            a = dict(rd).get(k)
            b = next(iter(values_at(ops, k)), None)
            if a != b:
                print('F6 rest value', k, ops)
                bad += 1
    # and the restriction is what the spec says too
    if rd != spec_denotes(rest):
        print('F6 rest vs spec', ops)
        bad += 1

    # F8: the writers of a concatenation are the union of the writers
    w0 = v0[0]
    for i in range(len(ops) + 1):
        if w0 != view(ops[:i])[0] | view(ops[i:])[0]:
            print('F8 writers', ops, i)
            bad += 1
    stats['histories'] += 1
    stats['ops'] += len(ops)
    if vd is None:
        stats['conflicted'] += 1
    return bad


def check_disjoint(ops1, ops2, stats):
    """F7: clean + clean over disjoint keys = clean, document = union."""
    if keys_of(ops1) & keys_of(ops2):
        return 0
    # renumber ops2 so ids stay distinct and neither side saw the other
    shift = max([oid(o) for o in ops1], default=-1) + 1
    ops2 = [mk(oid(o) + shift, okey(o), oval(o), {i + shift for i in opast(o)}) for o in ops2]
    d1, d2 = view_denotes(ops1), view_denotes(ops2)
    u = view_denotes(list(ops1) + list(ops2))
    bad = 0
    if d1 is not None and d2 is not None:
        if u is None or u != d1 | d2:
            print('F7 disjoint_clean', ops1, ops2, d1, d2, u)
            bad += 1
        stats['disjoint'] += 1
    return bad


# ---------- the three behaviours, on real manifests ----------

MANIFEST = {
    ('version',): '"1.1.0"',
    ('packagesDir',): '".lake/packages"',
    ('name',): '"spec"',
    ('lakeDir',): '".lake"',
    ('packages', 'batteries', 'url'): '"https://github.com/leanprover-community/batteries"',
    ('packages', 'batteries', 'rev'): '"aaaa"',
    ('packages', 'batteries', 'inputRev'): '"main"',
    ('packages', 'plausible', 'url'): '"https://github.com/leanprover-community/plausible"',
    ('packages', 'plausible', 'rev'): '"bbbb"',
    ('packages', 'plausible', 'inputRev'): '"main"',
}


def base_change(doc, cid=0):
    """One change that writes every field of `doc`, seeing nothing."""
    ops, past = [], []
    for i, (k, v) in enumerate(sorted(doc.items())):
        ops.append(mk((cid, i), k, v, frozenset(past)))
        past.append((cid, i))
    return ops


def bump(base_ops, cid, key, val):
    """A change that rewrites one field: the line of `key` is deleted and a new
    one inserted, as the line diff of a one-field edit does. Both ops see every
    op of the base, and the insert also sees the delete (as the k-th op of a
    change sees the first k-1, Fast.Env.expand)."""
    past = [oid(o) for o in base_ops]
    unset = mk((cid, 0), key, None, frozenset(past))
    setop = mk((cid, 1), key, val, frozenset(past + [(cid, 0)]))
    return [unset, setop]


FULL_MANIFEST = MANIFEST

# A cut-down manifest, so the serial specification (factorial in the number of
# ops) can be enumerated for the same three behaviours.
SMALL_MANIFEST = {
    ('version',): '"1.1.0"',
    ('packages', 'batteries', 'rev'): '"aaaa"',
    ('packages', 'plausible', 'rev'): '"bbbb"',
}


def check_behaviours(doc=None, spec=True):
    """B1-B3 on `doc` (the real manifest by default). With `spec`, also against
    the serial specification, which only scales to a few ops."""
    bad = 0
    MANIFEST = FULL_MANIFEST if doc is None else doc
    base = base_change(MANIFEST)
    kb = ('packages', 'batteries', 'rev')
    kp = ('packages', 'plausible', 'rev')

    # B1: different dependencies
    a = bump(base, 1, kb, '"cccc"')
    b = bump(base, 2, kp, '"dddd"')
    ops = base + a + b
    d = view_denotes(ops)
    if d is None:
        print('B1 different deps conflict', conflict_keys(ops))
        bad += 1
    else:
        want = dict(MANIFEST)
        want[kb] = '"cccc"'
        want[kp] = '"dddd"'
        if dict(d) != want:
            print('B1 wrong merge', sorted(set(d.items()) ^ set(want.items())))
            bad += 1
    if spec and spec_denotes(ops) != d:
        print("B1 spec disagrees")
        bad += 1

    # B2: the same dependency to different revisions, conflict on that field only
    a = bump(base, 1, kb, '"cccc"')
    b = bump(base, 2, kb, '"eeee"')
    ops = base + a + b
    ck = conflict_keys(ops)
    if ck != {kb}:
        print('B2 conflict keys', ck)
        bad += 1
    rest = [o for o in ops if okey(o) != kb]
    rd = view_denotes(rest)
    want = {k: v for k, v in MANIFEST.items() if k != kb}
    if rd is None or dict(rd) != want:
        print('B2 rest of the manifest not readable', rd)
        bad += 1
    if spec and spec_denotes(ops) is not None:
        print("B2 spec says clean")
        bad += 1

    # B3: the same dependency to the same revision
    a = bump(base, 1, kb, '"cccc"')
    b = bump(base, 2, kb, '"cccc"')
    ops = base + a + b
    d = view_denotes(ops)
    want = dict(MANIFEST)
    want[kb] = '"cccc"'
    if d is None or dict(d) != want:
        print('B3 same rev conflicts', conflict_keys(ops), d)
        bad += 1
    if spec and spec_denotes(ops) != d:
        print("B3 spec disagrees")
        bad += 1

    # the toolchain: one field
    tbase = base_change({('toolchain',): 'leanprover/lean4:v4.34.1'}, 0)
    kt = ('toolchain',)
    up = bump(tbase, 1, kt, 'leanprover/lean4:v4.35.0')
    down = bump(tbase, 2, kt, 'leanprover/lean4:v4.36.0')
    if conflict_keys(tbase + up + down) != {kt}:
        print('B2 toolchain: no conflict on the field')
        bad += 1
    if spec_denotes(tbase + up + down) is not None:
        print('B2 toolchain: spec says clean')
        bad += 1
    same = bump(tbase, 2, kt, 'leanprover/lean4:v4.35.0')
    d = view_denotes(tbase + up + same)
    if d is None or dict(d) != {kt: 'leanprover/lean4:v4.35.0'}:
        print('B3 toolchain: identical bumps conflict', d)
        bad += 1
    if spec_denotes(tbase + up + same) != d:
        print('B3 toolchain: spec disagrees')
        bad += 1

    # three-way: two deps bumped and the toolchain bumped, all concurrent
    doc = dict(MANIFEST)
    base = base_change(doc)
    a = bump(base, 1, kb, '"cccc"')
    b = bump(base, 2, kp, '"dddd"')
    c = bump(base, 3, ('version',), '"1.2.0"')
    ops = base + a + b + c
    d = view_denotes(ops)
    want = dict(doc)
    want[kb], want[kp], want[('version',)] = '"cccc"', '"dddd"', '"1.2.0"'
    if d is None or dict(d) != want:
        print('B1 three concurrent field changes', conflict_keys(ops))
        bad += 1
    # ... and in every landing order (F1 at the change level)
    for order in itertools.permutations([a, b, c]):
        ops2 = base + [o for ch in order for o in ch]
        if view_denotes(ops2) != d:
            print('B1 landing order matters', order)
            bad += 1
            break
    return bad


def main(seed, n):
    # the three behaviours: on the real manifest against the view, and on a
    # cut-down one against the serial specification as well
    bad = check_behaviours(spec=False)
    bad += check_behaviours(SMALL_MANIFEST, spec=True)
    stats = dict(histories=0, ops=0, conflicted=0, disjoint=0)
    rng = random.Random(seed)

    # exhaustive: two keys, three values (set 1, set 2, remove), up to 3 ops
    keys = [('a',), ('b',)]
    vals = ['1', '2', None]
    seen = []
    for ops in histories(keys, vals, 3):
        bad += check(ops, stats, rng)
        if len(ops) <= 2:
            seen.append(ops)
    for o1 in seen:
        for o2 in seen:
            bad += check_disjoint([o for o in o1 if okey(o) == ('a',)],
                                  [o for o in o2 if okey(o) == ('b',)], stats)

    # exhaustive: two keys, three values, up to 4 ops (the deepest sweep)
    for ops in histories(keys, vals, 4):
        bad += check(ops, stats, rng)

    # exhaustive: three keys, two values, up to 4 ops
    for ops in histories([('a',), ('b',), ('c',)], ['1', '2'], 4):
        bad += check(ops, stats, rng)

    # random larger histories: up to 6 ops over 3 keys and 3 values
    for _ in range(n):
        ops, ids = [], []
        for i in range(rng.randrange(1, 7)):
            past = frozenset(rng.sample(ids, rng.randrange(len(ids) + 1))) if ids else frozenset()
            # close it downwards
            grew = True
            while grew:
                grew = False
                for o in ops:
                    if oid(o) in past and not opast(o) <= past:
                        past = past | opast(o)
                        grew = True
            ops.append(mk(i, rng.choice([('a',), ('b',), ('c',)]),
                          rng.choice(['1', '2', None]), past))
            ids.append(i)
        bad += check(ops, stats, rng)

    print('seed', seed, 'bad', bad, stats)
    return bad


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    sys.exit(1 if main(seed, n) else 0)
