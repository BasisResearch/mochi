"""Brute-force the store-directory swap protocol (ext4 and macOS) before Lean.

MODEL (as spec/Mochi/Swap/FS.lean). The parent directory holds store directories
by name. Each store directory is a directory as in crash_check.py (durable and
cached entries, pending creates/unlinks, files by inode). The parent has durable
and cached entries (name -> directory id) and pending operations (mkdir n,
rename a b, rmdir n). `fsyncparent` persists the pending operations; a failed
one persists a prefix and then, by platform:
  ext4   keeps the rest pending (a later fsyncparent persists them)
  macos  keeps the rest pending, or drops it (never persisted), per failure
A power loss persists a prefix of the parent's pending operations; a store
directory not named in the durable parent is gone.
Files and file operations are as in crash_check.py (fsync failure drops).

NAMES. `.mochi` is the store; staging directories `s<k>` and retired ones `o<k>`.

PROTOCOL (as spec/Mochi/Swap/Wal.lean; one process: boot, at most one batch).
  boot  If `.mochi` exists, has no `dirty`, and both files have no torn tail:
        report them (fast path). Otherwise the slow path:
        - list; if `.mochi` exists, read its generation g (the index in its
          `complete`, 0 if none).
        - source: `.mochi` if it exists; else the highest `s<k>` holding
          `complete` (a failed read exits); else the highest `o<k>`; else empty.
          (The `o<k>` case is not needed for safety: variant refuse-old exits
          there instead and also passes. It is there so that recovery finishes
          from *any* state without faults, `recover_live`.)
        - n = 1 + max(every index in the listing, g); mkdir s<n>; create dirty,
          objects, log in it; write the source's valid frames; fsync both;
          create complete and write n into it; fsyncdir s<n>.
        - if `.mochi` exists, rename it to o<n>; rename s<n> to `.mochi`;
          fsyncparent.
        - unlink `dirty` from `.mochi` (it keeps `complete`); remove every other
          s<k>/o<k>: `complete` first, then its other files, then rmdir (best
          effort, unsynced).
        - report.
  serve as crash_cli_check.py: create dirty, append+fsync objects, append+fsync
        log, ack, unlink dirty; repair on failure; a failed repair leaves dirty.

renamedir refuses an existing target: the shell must use RENAME_NOREPLACE
(Linux) / RENAME_EXCL (macOS), since plain rename(2) replaces an empty dir.
Deterministic errors (eexist, enotempty, enoent) cost no fault.

Checks at every report: T10, stability, files hold exactly the report.
Liveness: a process in which no call failed reaches its report ("stuck"
otherwise). A process that exits restarts for free; the restarts are capped
(len(reqs) + 3 + faults) and every cut is counted and printed as `cut`; a cut
run always contains a stuck process, which the liveness check reports.
Usage: crash_swap_check.py PLATFORM [crashes] [faults] [batches] [VARIANT] [random ITERS SEED]
PLATFORM: ext4 | macos. VARIANT: good (default) | fixed-names (staging is
always `s0`, retired `o0`, a leftover is deleted first) | no-complete (the
`.mochi`-missing case takes the highest s<k> without checking `complete`) |
early-cleanup (leftovers are removed before the swap) | lowest-staging (the
`.mochi`-missing case takes the lowest complete s<k>) | refuse-old (exit
instead of falling back to the highest o<k>) | cache-index (n from the listing
alone, no generation: the bug tools/crash_swap_replay.py exhibits).
With `random ITERS SEED`, random walks within the budgets instead of the
exhaustive search.
"""
import sys, itertools
from crash_check import frames, read_frames, apply_op, apply_ops, partials, allowed

OBJ, LOG, DIRTY, DONE, M = 'objects', 'log', 'dirty', 'complete', '.mochi'

def dapply(ents, ops):
    ents = dict(ents)
    for o in ops:
        if o[0] == 'c': ents[o[1]] = o[2]
        elif o[0] == 'u': ents.pop(o[1], None)
    return tuple(sorted(ents.items()))
def dparts(ents, ops): return sorted({dapply(ents, ops[:k]) for k in range(len(ops) + 1)})

def papply(ents, ops):
    ents = dict(ents)
    for o in ops:
        if o[0] == 'mk': ents[o[1]] = o[2]
        elif o[0] == 'mv':
            if o[1] in ents: ents[o[2]] = ents.pop(o[1])
        elif o[0] == 'rm': ents.pop(o[1], None)
    return tuple(sorted(ents.items()))
def pparts(ents, ops): return sorted({papply(ents, ops[:k]) for k in range(len(ops) + 1)})

class FS:
    def __init__(s):
        s.pdur = s.pcache = s.ppend = ()     # parent: name -> dir id
        s.dirs = {}                          # dir id -> (ddur, dcache, dpend)
        s.files = {}; s.next = 0; s.dnext = 0
    def copy(s):
        t = FS(); t.pdur, t.pcache, t.ppend = s.pdur, s.pcache, s.ppend
        t.dirs = dict(s.dirs); t.files = dict(s.files); t.next = s.next; t.dnext = s.dnext
        return t
    def did(s, n): return dict(s.pcache).get(n)
    def ino(s, d, f):
        i = s.did(d)
        return None if i is None else dict(s.dirs[i][1]).get(f)

def syscall(plat, fs, call, faults):
    op = call[0]; outs = []
    fail = lambda: [(('err',), fs.copy())] if faults > 0 else []
    if op == 'list':
        return [(('ok', tuple(sorted(n for n, _ in fs.pcache))), fs.copy())] + fail()
    if op == 'mkdir':
        if fs.did(call[1]) is not None: return [(('eexist',), fs.copy())] + fail()
        t = fs.copy(); d = t.dnext; t.dnext += 1; t.dirs[d] = ((), (), ())
        o = ('mk', call[1], d); t.pcache = papply(t.pcache, [o]); t.ppend = t.ppend + (o,)
        return [(('ok',), t)] + fail()
    if op == 'renamedir':
        if fs.did(call[1]) is None: return [(('enoent',), fs.copy())] + fail()
        if fs.did(call[2]) is not None: return [(('eexist',), fs.copy())] + fail()   # RENAME_NOREPLACE / RENAME_EXCL
        t = fs.copy(); o = ('mv', call[1], call[2])
        t.pcache = papply(t.pcache, [o]); t.ppend = t.ppend + (o,)
        return [(('ok',), t)] + fail()
    if op == 'rmdir':
        d = fs.did(call[1])
        if d is None: return [(('enoent',), fs.copy())] + fail()
        if fs.dirs[d][1]: return [(('enotempty',), fs.copy())] + fail()
        t = fs.copy(); o = ('rm', call[1])
        t.pcache = papply(t.pcache, [o]); t.ppend = t.ppend + (o,)
        return [(('ok',), t)] + fail()
    if op == 'fsyncparent':
        t = fs.copy(); t.pdur = papply(fs.pdur, fs.ppend); t.ppend = (); outs = [(('ok',), t)]
        if faults > 0:
            for k in range(len(fs.ppend) + 1):
                t = fs.copy(); t.pdur = papply(fs.pdur, fs.ppend[:k])
                t.ppend = fs.ppend[k:]
                outs.append((('err',), t))
                if plat == 'macos' and k < len(fs.ppend):      # macos may also drop the rest
                    t = fs.copy(); t.pdur = papply(fs.pdur, fs.ppend[:k]); t.ppend = ()
                    outs.append((('err',), t))
        return outs
    # operations inside a store directory: call = (op, dirname, filename, ...)
    dn, f = call[1], call[2] if len(call) > 2 else None
    d = fs.did(dn)
    if op == 'fsyncdir':
        if d is None: return [(('enoent',), fs.copy())]
        dd, dc, dp = fs.dirs[d]
        t = fs.copy(); t.dirs[d] = (dapply(dd, dp), dc, ()); outs = [(('ok',), t)]
        if faults > 0:
            for p in dparts(dd, dp):
                t = fs.copy(); t.dirs[d] = (p, dc, ()); outs.append((('err',), t))
        return outs
    if d is None: return [(('enoent',), fs.copy())] + fail()
    dd, dc, dp = fs.dirs[d]
    i = dict(dc).get(f)
    if op == 'read':
        if i is None: return [(('enoent',), fs.copy())] + fail()
        return [(('ok', fs.files[i][1]), fs.copy())] + fail()
    if op == 'create':
        if i is not None: return [(('eexist',), fs.copy())] + fail()
        t = fs.copy(); j = t.next; t.next += 1; t.files[j] = ((), (), ())
        o = ('c', f, j); t.dirs[d] = (dd, dapply(dc, [o]), dp + (o,))
        return [(('ok',), t)] + fail()
    if op == 'unlink':
        if i is None: return [(('enoent',), fs.copy())] + fail()
        t = fs.copy(); o = ('u', f); t.dirs[d] = (dd, dapply(dc, [o]), dp + (o,))
        return [(('ok',), t)] + fail()
    if i is None: return [(('enoent',), fs.copy())] + fail()
    dur, cache, pend = fs.files[i]
    if op == 'trunc':
        t = fs.copy(); o = ('t', call[3]); t.files[i] = (dur, apply_op(cache, o), pend + (o,))
        return [(('ok',), t)] + fail()
    if op in ('write', 'append'):
        off, data = (len(cache), call[3]) if op == 'append' else (0, call[3])
        for j in range(len(data) + 1):
            if j < len(data) and faults == 0: continue
            t = fs.copy(); o = ('w', off, data[:j])
            t.files[i] = (dur, apply_op(cache, o), pend + ((o,) if j else ()))
            outs.append((('ok', j) if j == len(data) else ('short', j), t))
        return outs + fail()
    if op == 'fsync':
        t = fs.copy(); t.files[i] = (apply_ops(dur, pend), cache, ()); outs = [(('ok',), t)]
        if faults > 0:
            for p in partials(dur, pend):
                t = fs.copy(); t.files[i] = (p, cache, ()); outs.append((('err',), t))
        return outs
    raise ValueError(call)

def power_loss(fs):
    res = []
    for pd in pparts(fs.pdur, fs.ppend):
        live = sorted({i for _, i in pd})
        dir_choices = [dparts(fs.dirs[i][0], fs.dirs[i][2]) for i in live]
        for dsel in itertools.product(*dir_choices):
            inodes = sorted({j for ents in dsel for _, j in ents})
            for combo in itertools.product(*[partials(fs.files[j][0], fs.files[j][2]) for j in inodes]):
                t = FS(); t.pdur = t.pcache = pd; t.next = fs.next; t.dnext = fs.dnext
                t.dirs = {i: (e, e, ()) for i, e in zip(live, dsel)}
                t.files = {j: (b, b, ()) for j, b in zip(inodes, combo)}
                res.append(t)
    return res

def valid(c): return frames(read_frames(c)[0])
def idx(n): return int(n[1:])

def slow(v):
    """The slow path. Returns (co, cl) reported, or None (exit)."""
    r = yield ('list',)
    if r[0] != 'ok': return None
    names = r[1]
    stg = sorted((n for n in names if n[0] == 's'), key=idx)
    ret = sorted((n for n in names if n[0] == 'o'), key=idx)
    if v == 'early-cleanup':
        for n in stg + ret:
            for f in (DIRTY, OBJ, LOG, DONE):
                yield ('unlink', n, f)
            yield ('rmdir', n)
        stg, ret = [], []
    # the source
    src = None
    if M in names: src = M
    else:
        for n in (stg if v == 'lowest-staging' else reversed(stg)):
            r = yield ('read', n, DONE)
            if r[0] == 'ok' or v == 'no-complete': src = n; break
            if r[0] != 'enoent': return None
        if src is None and ret:
            if v == 'refuse-old': return None
            src = ret[-1]
    # the store's generation: the index recorded in `.mochi`'s `complete`
    gen = 0
    if M in names and v != 'cache-index':
        r = yield ('read', M, DONE)
        if r[0] == 'ok': gen = r[1][0] if len(r[1]) == 1 else 0
        elif r[0] != 'enoent': return None
    co = cl = ()
    if src is not None:
        r = yield ('read', src, OBJ)
        if r[0] == 'ok': co = r[1]
        elif r[0] != 'enoent': return None
        r = yield ('read', src, LOG)
        if r[0] == 'ok': cl = r[1]
        elif r[0] != 'enoent': return None
    # a fresh staging directory
    if v == 'fixed-names':
        for n in ('s0', 'o0'):
            if n in names and n != src:
                for f in (DIRTY, OBJ, LOG, DONE): yield ('unlink', n, f)
                yield ('rmdir', n)
        k = 0
    else:
        k = 1 + max([idx(n) for n in stg + ret] + [gen])
    S, O = 's%d' % k, 'o%d' % k
    r = yield ('mkdir', S)
    if r[0] != 'ok': return None
    for f in (DIRTY, OBJ, LOG):
        r = yield ('create', S, f)
        if r[0] != 'ok': return None
    for f, c in ((OBJ, co), (LOG, cl)):
        r = yield ('write', S, f, valid(c))
        if r[0] != 'ok': return None
        r = yield ('fsync', S, f)
        if r[0] != 'ok': return None
    r = yield ('create', S, DONE)
    if r[0] != 'ok': return None
    if v != 'cache-index':
        r = yield ('write', S, DONE, (k,))
        if r[0] != 'ok': return None
    r = yield ('fsyncdir', S)
    if r[0] != 'ok': return None
    if M in names:
        r = yield ('renamedir', M, O)
        if r[0] != 'ok': return None
    r = yield ('renamedir', S, M)
    if r[0] != 'ok': return None
    r = yield ('fsyncparent',)
    if r[0] != 'ok': return None
    if v == 'cache-index': yield ('unlink', M, DONE)
    yield ('unlink', M, DIRTY)
    if v != 'early-cleanup':
        order = (DIRTY, OBJ, LOG, DONE) if v == 'cache-index' else (DONE, DIRTY, OBJ, LOG)
        for n in [x for x in stg + ret if x != S] + ([O] if M in names else []):
            for f in order: yield ('unlink', n, f)
            yield ('rmdir', n)
    return valid(co), valid(cl)

def process(v, batch):
    r1 = yield ('read', M, OBJ); r2 = yield ('read', M, LOG); r3 = yield ('read', M, DIRTY)
    co = r1[1] if r1[0] == 'ok' else None
    cl = r2[1] if r2[0] == 'ok' else None
    if r3[0] == 'enoent' and co is not None and cl is not None and valid(co) == co and valid(cl) == cl:
        yield ('recovered', read_frames(co)[0], read_frames(cl)[0], 'fast')
    else:
        res = yield from slow(v)
        if res is None: return
        co, cl = res
        yield ('recovered', read_frames(co)[0], read_frames(cl)[0], 'slow')
    if batch is None: return
    i, (os_, rs) = batch
    yield ('begin', i)
    r = yield ('create', M, DIRTY)
    if r[0] not in ('ok', 'eexist'): return
    for f, b, base in ((OBJ, frames(os_), len(co)), (LOG, frames(rs), len(cl))):
        r = yield ('append', M, f, b)
        good = r[0] == 'ok'
        if good:
            r = yield ('fsync', M, f); good = r[0] == 'ok'
        if not good:
            r = yield ('trunc', M, f, base)
            if r[0] != 'ok': return
            r = yield ('fsync', M, f)
            if r[0] != 'ok': return
            yield ('unlink', M, DIRTY)
            return
    yield ('ack', i)
    yield ('unlink', M, DIRTY)

BOUNDARY = ('EXIT', 'EXIT+BOOT', 'EXIT+POWER', 'CRASH')

def check(plat, v, reqs, max_crash, max_fault, verbose=True):
    bad = [0]; runs = [0]; fast = [0]; slowc = [0]; cut = [0]
    def report(msg, hist):
        bad[0] += 1
        if verbose and bad[0] <= 2:
            print('VIOLATION', plat, v, msg)
            for h in hist: print('   ', h)
    def advance(batch, sends):
        g = process(v, batch)
        try:
            call = next(g)
            for x in sends: call = g.send(x)
            return call
        except StopIteration:
            return None
    def start(fs, nxt, issued, acked, crashes, faults, hist, last):
        # a process that exits without serving restarts for free, a bounded number of times
        # (the liveness check below makes a cut run a violation elsewhere; cuts are counted)
        if sum(1 for h in hist if h[0] in ('EXIT', 'EXIT+BOOT')) > len(reqs) + 3 + max_fault:
            cut[0] += 1; return
        batch = (nxt, reqs[nxt]) if nxt < len(reqs) else None
        go(fs, batch, nxt, [], issued, acked, crashes, faults, hist, last)
    def go(fs, batch, nxt, sends, issued, acked, crashes, faults, hist, last):
        call = advance(batch, sends)
        if call is None:
            runs[0] += 1
            # liveness: a process in which no call failed reaches `recovered`
            k = max([j for j, h in enumerate(hist) if h[0] in BOUNDARY] + [-1])
            mine = hist[k + 1:]
            if not any(h[0] == 'recovered' for h in mine) and \
               not any(len(h) == 2 and h[1][0] in ('err', 'short') for h in mine):
                report('stuck: boot exited without a failed call', hist)
            n2 = nxt + 1 if batch is not None and nxt in issued else nxt
            if n2 < len(reqs): start(fs.copy(), n2, issued, acked, crashes, faults, hist + [('EXIT',)], last)
            elif batch is not None:
                start(fs.copy(), n2, issued, acked, crashes, faults, hist + [('EXIT+BOOT',)], last)
            if crashes > 0:
                for fs2 in power_loss(fs):
                    start(fs2, n2, issued, acked, crashes - 1, faults, hist + [('EXIT+POWER',)], last)
            return
        if call[0] == 'recovered':
            objs, recs = call[1], call[2]
            (fast if call[3] == 'fast' else slowc)[0] += 1
            cache = lambda f: fs.files[fs.ino(M, f)][1] if fs.ino(M, f) is not None else ()
            if not allowed(objs, recs, reqs, issued, acked):
                report('recovered %s %s, issued %s acked %s' % (objs, recs, issued, sorted(acked)), hist)
            elif tuple(objs[:len(last[0])]) != last[0] or tuple(recs[:len(last[1])]) != last[1]:
                report('unstable: %s %s after %s' % (objs, recs, last), hist)
            elif cache(OBJ) != frames(objs) or cache(LOG) != frames(recs):
                report('files %s %s, recovered %s %s' % (cache(OBJ), cache(LOG), objs, recs), hist)
            return go(fs, batch, nxt, sends + [None], issued, acked, crashes, faults,
                      hist + [('recovered', recs, call[3])], (tuple(objs), tuple(recs)))
        if call[0] == 'begin':
            return go(fs, batch, nxt, sends + [None], issued + [call[1]], acked, crashes, faults, hist + [call], last)
        if call[0] == 'ack':
            return go(fs, batch, nxt, sends + [None], issued, acked | {call[1]}, crashes, faults, hist + [call], last)
        if crashes > 0:
            n2 = nxt + 1 if batch is not None and nxt in issued else nxt
            for fs2 in [fs.copy()] + power_loss(fs):
                start(fs2, n2, issued, acked, crashes - 1, faults, hist + [('CRASH',)], last)
        for res, fs2 in syscall(plat, fs, call, faults):
            go(fs2, batch, nxt, sends + [res], issued, acked, crashes, faults - (res[0] in ('err', 'short')),
               hist + [(call, res)], last)
    start(FS(), 0, [], frozenset(), max_crash, max_fault, [], ((), ()))
    return bad[0], runs[0], fast[0], slowc[0], cut[0]

def rcheck(plat, v, reqs, max_crash, max_fault, iters, seed, verbose=True):
    """Random walks: each execution makes random choices (crashes, faults,
    outcomes, power-loss states) within the budgets, with the same checks."""
    import random
    rnd = random.Random(seed); bad = 0; reports = 0
    for it in range(iters):
        fs = FS(); issued, acked = [], frozenset(); nxt = 0; last = ((), ())
        crashes, faults = max_crash, max_fault; hist = []; procs = 0; extra = True
        while procs < 3 * (len(reqs) + max_crash + max_fault + 2):
            procs += 1
            batch = (nxt, reqs[nxt]) if nxt < len(reqs) else None
            g = process(v, batch); res = None; first = True; mine_fault = False; recovered = False
            crashed = False
            while True:
                try: call = next(g) if first else g.send(res)
                except StopIteration: call = None
                first = False
                if call is None: break
                if call[0] == 'recovered':
                    objs, recs = call[1], call[2]; reports += 1; recovered = True
                    cache = lambda f: fs.files[fs.ino(M, f)][1] if fs.ino(M, f) is not None else ()
                    msg = None
                    if not allowed(objs, recs, reqs, issued, acked): msg = 'recovered %s %s' % (objs, recs)
                    elif tuple(objs[:len(last[0])]) != last[0] or tuple(recs[:len(last[1])]) != last[1]:
                        msg = 'unstable %s %s after %s' % (objs, recs, last)
                    elif cache(OBJ) != frames(objs) or cache(LOG) != frames(recs): msg = 'files'
                    if msg:
                        bad += 1
                        if verbose and bad <= 1:
                            print('VIOLATION', plat, v, msg, 'issued', issued, 'acked', sorted(acked))
                            for h in hist: print('   ', h)
                    last = (tuple(objs), tuple(recs)); hist.append(('recovered', recs)); res = None; continue
                if call[0] == 'begin': issued = issued + [call[1]]; hist.append(call); res = None; continue
                if call[0] == 'ack': acked = acked | {call[1]}; hist.append(call); res = None; continue
                if crashes > 0 and rnd.random() < 0.04:
                    crashes -= 1; crashed = True
                    if rnd.random() < 0.5: hist.append(('KILL',))
                    else:
                        fs = rnd.choice(power_loss(fs)); hist.append(('POWER', fs.pdur))
                    break
                outs = syscall(plat, fs, call, faults)
                oks = [o for o in outs if o[0][0] not in ('err', 'short')]
                pick = rnd.choice(oks) if oks and (rnd.random() < 0.85 or len(oks) == len(outs)) \
                    else rnd.choice([o for o in outs if o not in oks])
                res, fs = pick
                if res[0] in ('err', 'short'): faults -= 1; mine_fault = True
                hist.append((call, res[0]))
            if not crashed and not recovered and not mine_fault:
                bad += 1
                if verbose and bad <= 1:
                    print('VIOLATION', plat, v, 'stuck')
                    for h in hist: print('   ', h)
                break
            if batch is not None and nxt in issued: nxt += 1
            if nxt >= len(reqs) and not crashed:
                if not extra: break
                extra = False
            hist.append(('EXIT',) if not crashed else ('RESTART',))
    return bad, reports

VARIANTS = ('good', 'fixed-names', 'no-complete', 'early-cleanup', 'lowest-staging', 'refuse-old', 'cache-index')

if __name__ == '__main__':
    plat = sys.argv[1] if len(sys.argv) > 1 else 'macos'
    if plat not in ('ext4', 'macos'): sys.exit('platform: ext4 | macos')
    c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    f = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    v = sys.argv[5] if len(sys.argv) > 5 else 'good'
    if v not in VARIANTS: sys.exit('unknown variant ' + v)
    reqs = [(((5,),), ((0, 5),)), (((6,),), ((0, 6), (1, 6))), (((7,), (8,)), ((0, 7),))][:n]
    if len(sys.argv) > 6 and sys.argv[6] == 'random':
        iters, seed = int(sys.argv[7]), int(sys.argv[8])
        bad, reports = rcheck(plat, v, reqs, c, f, iters, seed)
        print(plat, v, 'random crashes', c, 'faults', f, 'batches', n, 'iters', iters, 'seed', seed,
              'violations', bad, 'reports', reports)
        sys.exit(0)
    bad, runs, fast, slowc, cut = check(plat, v, reqs, c, f)
    print(plat, v, 'crashes', c, 'faults', f, 'batches', n, 'violations', bad, 'executions', runs,
          'fast', fast, 'slow', slowc, 'cut', cut)
