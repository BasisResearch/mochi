"""Brute force for C25 P2, StaleD (docs/proof-plan-c25.md).

StaleD: a landed change c did not see wrote a path c read that is not a parsed
Lean file, or touched (edge rule, spec/Mochi/Decl/Edge.lean) a line of the span
of a declaration c reads, at that declaration's file.

Model: random histories per file from tools/decl_span_check.py's generator (S =
the change's past, U = unseen ops), several files, each U op owned by one of a
few unseen changes. c's declarations are random blocks of S's document. Checks:

  enc:   StaleD from its definition = stale on the footprint keys
         (path keys, ("d"|"i"|"u"|"v", atom, file) keys; a reader of a block with
         ends a, b reads every key of its span but ("v", a) and ("u", b));
  le:    StaleD -> the path-level Stale;
  sound: not StaleD -> every declaration read is the same block on main.

It also counts landings that are path-stale but not StaleD (what C25 removes),
a mutant that reads a declaration's live lines
instead of its span (sound must fail for it somewhere), and a mutant whose keys drop the file (atoms of different files alias): enc
must fail for it somewhere only if atom ids collide, so ids are drawn per file
from overlapping ranges to make the file part necessary.

Usage: python3 tools/decl_staleD_check.py [seed] [histories]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import lines_bruteforce as L
from decl_span_check import gen, reach_fn, block_ok


def edge_atoms(o, a, b):
    if o.raw[0] == 'del':
        return {o.raw[1]}
    _, c, u, v = o.raw
    t = {c}
    if u != b: t.add(u)
    if v != a: t.add(v)
    return t


def op_keys(o, f, with_file=True):
    w = (f,) if with_file else ()
    if o.raw[0] == 'del':
        return {('d', o.raw[1]) + w}
    _, c, u, v = o.raw
    return {('i', c) + w, ('u', u) + w, ('v', v) + w}


def read_keys(f, a, b, span, with_file=True):
    w = (f,) if with_file else ()
    ks = set()
    for y in span:
        ks |= {('d', y) + w, ('i', y) + w}
        if y != b: ks.add(('u', y) + w)
        if y != a: ks.add(('v', y) + w)
    return ks


def dr_enc(f, a, b, span):
    """C25-E (A): a declaration read stored as a read path (Decl/Stored.lean, drEnc)."""
    return ('@decl', str(a), str(b)) + tuple(str(y) for y in sorted(span)) + ('', 'k', str(f))


def read_keys_stored(p, exceptions=True):
    """The footprint keys of a stored read path (Stored.readKeys): strings only, nothing parsed."""
    if len(p) >= 3 and p[0] == '@decl':
        a, b, rest = p[1], p[2], list(p[3:])
        i = rest.index('') if '' in rest else len(rest)
        sp, k = rest[:i], tuple(rest[i + 1:])
        ks = set()
        for y in sp:
            ks |= {('d', y) + k, ('i', y) + k}
            if y != b or not exceptions: ks.add(('u', y) + k)
            if y != a or not exceptions: ks.add(('v', y) + k)
        return ks
    return {('p',) + p}


def op_keys_stored(o, f):
    k = ('k', str(f))
    if o.raw[0] == 'del':
        return {('d', str(o.raw[1])) + k}
    _, c, u, v = o.raw
    return {('i', str(c)) + k, ('u', str(u)) + k, ('v', str(v)) + k}


def main(seed, n):
    rng = random.Random(seed)
    st = dict(landings=0, decl_reads=0, staleD=0, path_stale=0, gained=0,
              enc_bad=0, le_bad=0, sound_bad=0, mutant_enc_bad=0, mutant_sound_bad=0,
              stored_bad=0, stored_old_bad=0, mutant_stored_bad=0)
    for _ in range(n):
        files, ok_all = {}, True
        for f in range(rng.randrange(1, 4)):
            ops, sv = gen(rng)
            S = [o for o in ops if o.id in sv]; U = [o for o in ops if o.id not in sv]
            dS, dA = L.graggle(S), L.graggle(ops)
            if dS is None or dA is None or not dS:
                ok_all = False; break
            files[f] = (S, U, list(dS), list(dA))
        if not ok_all:
            continue
        st['landings'] += 1
        n_unseen = rng.randrange(1, 4)
        owner = {}  # (file, op id) -> unseen change
        for f, (S, U, dS, dA) in files.items():
            for o in U:
                owner[(f, o.id)] = rng.randrange(n_unseen)
        lean = {f for f in files if rng.random() < 0.8}       # files the parser handles
        reads = {f for f in files if rng.random() < 0.8}
        other = {f for f in reads if f not in lean}          # path-level reads
        D = []  # (file, block)
        for f in reads & lean:
            S, U, dS, dA = files[f]
            i = 0
            while i < len(dS):                               # cut the doc into declarations
                j = min(len(dS), i + rng.randrange(1, 4))
                if rng.random() < 0.6:
                    D.append((f, dS[i:j]))
                i = j
        st['decl_reads'] += len(D)
        spans = []
        for f, X in D:
            S = files[f][0]
            reach = reach_fn(S)
            ins_S = {o.raw[1] for o in S if o.raw[0] == 'ins'}
            a, b = X[0], X[-1]
            spans.append(set(X) | {y for y in ins_S if y in reach(a) and b in reach(y)})
        # StaleD from the definition, per unseen change
        def staleD_of(ch, spans=spans):
            for f in other:
                if any(owner[(f, o.id)] == ch for o in files[f][1]):
                    return True
            for (f, X), sp in zip(D, spans):
                for o in files[f][1]:
                    if owner[(f, o.id)] == ch and edge_atoms(o, X[0], X[-1]) & sp:
                        return True
            return False
        staleD = any(staleD_of(ch) for ch in range(n_unseen))
        # footprint keys
        def fp(with_file):
            rk = {('p', f) for f in other}
            for (f, X), sp in zip(D, spans):
                rk |= read_keys(f, X[0], X[-1], sp, with_file)
            for ch in range(n_unseen):
                wk = set()
                for f, (S, U, dS, dA) in files.items():
                    for o in U:
                        if owner[(f, o.id)] == ch:
                            wk |= {('p', f)} | op_keys(o, f, with_file)
                if wk & rk:
                    return True
            return False
        st['enc_bad'] += fp(True) != staleD
        # C25-E (A): the reads stored with the change (plain paths, then encoded
        # declaration reads), read back as keys by the engine (staleS_iff)
        def fp_stored(reads_stored, exceptions=True):
            rk = set()
            for q in reads_stored:
                rk |= read_keys_stored(q, exceptions)
            for ch in range(n_unseen):
                wk = set()
                for f, (S, U, dS, dA) in files.items():
                    for o in U:
                        if owner[(f, o.id)] == ch:
                            wk |= {('p', 'f%d' % f)} | op_keys_stored(o, f)
                if wk & rk:
                    return True
            return False
        stored = [('f%d' % f,) for f in sorted(other)] + [dr_enc(f, X[0], X[-1], sp) for (f, X), sp in zip(D, spans)]
        st['stored_bad'] += fp_stored(stored) != staleD
        st['mutant_stored_bad'] += fp_stored(stored, False) != staleD
        # a change stored before C25-E: every read a plain path; its flag is the per-path one (staleS_old)
        st['stored_old_bad'] += fp_stored([('f%d' % f,) for f in sorted(reads)]) != any(files[f][1] for f in reads)
        st['mutant_enc_bad'] += fp(False) != staleD
        path_stale = any(files[f][1] for f in reads)
        st['staleD'] += staleD; st['path_stale'] += path_stale
        st['le_bad'] += staleD and not path_stale
        st['gained'] += path_stale and not staleD
        # mutant: the declarations' live lines instead of their spans
        if not any(staleD_of(ch, [set(X) for f, X in D]) for ch in range(n_unseen)):
            st['mutant_sound_bad'] += any(not block_ok(files[f][3], X) for f, X in D)
        if not staleD:
            for f, X in D:
                if not block_ok(files[f][3], X):
                    st['sound_bad'] += 1
    print('seed', seed, st)
    return st


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    r = main(seed, n)
    sys.exit(1 if r['enc_bad'] or r['le_bad'] or r['sound_bad'] else 0)
