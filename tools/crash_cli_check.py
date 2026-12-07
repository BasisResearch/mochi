"""Brute-force the whole-CLI crash protocol (Q7) before stating it in Lean.

Extends crash_check.py's model with
  * the parent directory: whether `.mochi` exists durably (rdur), in the cache
    (rcache), and whether its `mkdir` is pending (rpend). `fsyncparent` makes a
    pending mkdir durable. Assumption (see variant drop-parent): a *failed*
    fsyncparent persists the mkdir or leaves it pending (retried later); it
    does not drop it. A power loss may or may not persist a pending mkdir; if
    `.mochi` is not durable afterwards, the store directory is gone (empty).
  * `unlink` in the store directory.

The CLI: each `mochi` process boots, serves at most one batch, and exits; the
next process starts after a kill (cache kept) or a power loss.

  boot  read objects, log, dirty. Fast path if `dirty` is absent and both files
        exist with no torn tail: report them (`recovered`). Otherwise the slow
        path: mkdir .mochi (eexist ok), create dirty (eexist ok),
        fsyncparent, then crash_check's recovery (copy, fsync, rename,
        fsyncdir), unlink dirty, report.
  serve create dirty (eexist ok), append objects + fsync, append records +
        fsync, ack, unlink dirty. A failed append or fsync: truncate back +
        fsync (repair), then unlink dirty; if repair fails, exit (dirty stays).

Checks at every report: T10 (`allowed`), stability (each report extends the
previous), and that both files hold exactly the reported frames.

Usage: crash_cli_check.py VARIANT [crashes] [faults] [batches]
VARIANTS: good; no-marker (fast path ignores dirty); late-marker (dirty created
after the objects append); no-serve-marker (serving creates no marker);
no-parent-sync (no fsyncparent); drop-parent (good, but a failed fsyncparent
drops the pending mkdir, as fsyncdir does).

Every call but fsync/fsyncdir may also fail with no effect (as Lean's
`Step.fail`). After the last batch one more process boots (a kill), so a
kill after the last change is explored. The run also counts
fast-path reports, to show the fast path is taken.
"""
import sys, itertools
from crash_check import frames, read_frames, apply_op, apply_ops, partials, dir_apply, dir_partials, allowed

OBJ, LOG, DIRTY = 'objects', 'log', 'dirty'
VARIANTS = ('good', 'no-marker', 'late-marker', 'no-serve-marker', 'no-parent-sync', 'drop-parent')

class FS:
    def __init__(s):
        s.ddur = s.dcache = s.dpend = ()
        s.files = {}; s.next = 0
        s.rdur = s.rcache = s.rpend = False
    def copy(s):
        t = FS()
        t.ddur, t.dcache, t.dpend, t.files, t.next = s.ddur, s.dcache, s.dpend, dict(s.files), s.next
        t.rdur, t.rcache, t.rpend = s.rdur, s.rcache, s.rpend
        return t
    def ino(s, n): return dict(s.dcache).get(n)
    def key(s): return (s.ddur, s.dcache, s.dpend, tuple(sorted(s.files.items())), s.next, s.rdur, s.rcache, s.rpend)

def syscall(v, fs, call, faults):
    op = call[0]; outs = []
    fail = lambda: [(('err',), fs.copy())] if faults > 0 else []
    if op == 'mkdir':
        if fs.rcache: return [(('eexist',), fs.copy())] + fail()
        t = fs.copy(); t.rcache = True; t.rpend = True
        return [(('ok',), t)] + fail()
    if op == 'fsyncparent':
        t = fs.copy(); t.rdur = fs.rdur or fs.rpend; t.rpend = False; outs = [(('ok',), t)]
        if faults > 0:
            t = fs.copy(); t.rdur = fs.rdur or fs.rpend; t.rpend = False; outs.append((('err',), t))
            t = fs.copy()
            if v == 'drop-parent': t.rpend = False
            outs.append((('err',), t))
        return outs
    if op == 'unlink':
        if fs.ino(call[1]) is None: return [(('enoent',), fs.copy())] + fail()
        t = fs.copy(); o = ('u', call[1])
        d = dict(t.dcache); d.pop(call[1]); t.dcache = tuple(sorted(d.items())); t.dpend = t.dpend + (o,)
        return [(('ok',), t)] + fail()
    # the store directory's calls, as in crash_check
    if op == 'read':
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())] + fail()
        return [(('ok', fs.files[i][1]), fs.copy())] + fail()
    if op == 'create':
        if fs.ino(call[1]) is not None: return [(('eexist',), fs.copy())] + fail()
        t = fs.copy(); i = t.next; t.next += 1
        t.files[i] = ((), (), ()); t.dcache = dir_apply2(t.dcache, [('c', call[1], i)])
        t.dpend = t.dpend + (('c', call[1], i),)
        return [(('ok',), t)] + fail()
    if op == 'rename':
        if fs.ino(call[1]) is None: return [(('enoent',), fs.copy())] + fail()
        t = fs.copy(); o = ('r', call[1], call[2])
        t.dcache = dir_apply2(t.dcache, [o]); t.dpend = t.dpend + (o,)
        return [(('ok',), t)] + fail()
    if op in ('write', 'append', 'trunc'):
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())] + fail()
        dur, cache, pend = fs.files[i]
        if op == 'trunc':
            t = fs.copy(); o = ('t', call[2]); t.files[i] = (dur, apply_op(cache, o), pend + (o,))
            return [(('ok',), t)] + fail()
        off, d = (len(cache), call[2]) if op == 'append' else (call[2], call[3])
        for j in range(len(d) + 1):
            if j < len(d) and faults == 0: continue
            t = fs.copy(); o = ('w', off, d[:j])
            t.files[i] = (dur, apply_op(cache, o), pend + ((o,) if j else ()))
            outs.append((('ok', j) if j == len(d) else ('short', j), t))
        return outs + fail()
    if op == 'fsync':
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())]
        dur, cache, pend = fs.files[i]
        t = fs.copy(); t.files[i] = (apply_ops(dur, pend), cache, ()); outs = [(('ok',), t)]
        if faults > 0:
            for p in partials(dur, pend):
                t = fs.copy(); t.files[i] = (p, cache, ()); outs.append((('err',), t))
        return outs
    if op == 'fsyncdir':
        t = fs.copy(); t.ddur = dir_apply2(fs.ddur, fs.dpend); t.dpend = (); outs = [(('ok',), t)]
        if faults > 0:
            for p in dir_partials2(fs.ddur, fs.dpend):
                t = fs.copy(); t.ddur = p; t.dpend = (); outs.append((('err',), t))
        return outs
    raise ValueError(call)

def dir_apply2(ents, ops):
    ents = dict(ents)
    for o in ops:
        if o[0] == 'c': ents[o[1]] = o[2]
        elif o[0] == 'r':
            if o[1] in ents: ents[o[2]] = ents.pop(o[1])
        elif o[0] == 'u': ents.pop(o[1], None)
    return tuple(sorted(ents.items()))
def dir_partials2(ents, ops):
    return sorted({dir_apply2(ents, ops[:k]) for k in range(len(ops) + 1)})

def power_loss(fs):
    res = []
    for rd in sorted({fs.rdur, fs.rdur or fs.rpend}):
        if not rd:   # `.mochi` is gone
            t = FS(); t.next = fs.next; res.append(t); continue
        for d in dir_partials2(fs.ddur, fs.dpend):
            live = sorted({i for _, i in d})
            for combo in itertools.product(*[partials(fs.files[i][0], fs.files[i][2]) for i in live]):
                t = FS(); t.ddur = t.dcache = d; t.next = fs.next
                t.files = {i: (b, b, ()) for i, b in zip(live, combo)}
                t.rdur = t.rcache = True
                res.append(t)
    return res

def valid(c): return frames(read_frames(c)[0])

# ---------------- the protocol (one process) ----------------
def recovery(v):
    """The slow path after the parent steps: crash_check's recovery. Returns the
    read contents or None (exit)."""
    cs = {}
    for f in (OBJ, LOG):
        r = yield ('read', f)
        if r[0] == 'enoent':
            r = yield ('create', f)
            if r[0] != 'ok': return None
            cs[f] = ()
        elif r[0] != 'ok': return None
        else: cs[f] = r[1]
    for f in (OBJ, LOG):
        t = f + '.tmp'
        r = yield ('create', t)
        if r[0] == 'eexist': r = yield ('trunc', t, 0)
        if r[0] != 'ok': return None
        r = yield ('write', t, 0, valid(cs[f]))
        if r[0] != 'ok': return None
        r = yield ('fsync', t)
        if r[0] != 'ok': return None
        r = yield ('rename', t, f)
        if r[0] != 'ok': return None
    r = yield ('fsyncdir',)
    if r[0] != 'ok': return None
    return cs

def process(v, batch):
    """One `mochi` process: boot, then serve `batch` (or nothing)."""
    co = cl = None
    r = yield ('read', OBJ)
    if r[0] == 'ok': co = r[1]
    r = yield ('read', LOG)
    if r[0] == 'ok': cl = r[1]
    r = yield ('read', DIRTY)
    clean = (v == 'no-marker' or r[0] == 'enoent')
    if clean and co is not None and cl is not None and valid(co) == co and valid(cl) == cl:
        yield ('recovered', read_frames(co)[0], read_frames(cl)[0])
    else:
        r = yield ('mkdir',)
        if r[0] not in ('ok', 'eexist'): return
        r = yield ('create', DIRTY)
        if r[0] not in ('ok', 'eexist'): return
        if v != 'no-parent-sync':
            r = yield ('fsyncparent',)
            if r[0] != 'ok': return
        cs = yield from recovery(v)
        if cs is None: return
        yield ('unlink', DIRTY)          # failure leaves dirty: the next boot recovers
        co, cl = valid(cs[OBJ]), valid(cs[LOG])
        yield ('recovered', read_frames(co)[0], read_frames(cl)[0])
    if batch is None: return
    i, (os_, rs) = batch
    yield ('begin', i)
    if v not in ('late-marker', 'no-serve-marker'):
        r = yield ('create', DIRTY)
        if r[0] not in ('ok', 'eexist'): return
    lo, ll = len(co), len(cl)
    bo, bl = frames(os_), frames(rs)
    for f, b, base in ((OBJ, bo, lo), (LOG, bl, ll)):
        r = yield ('append', f, b)
        good = r[0] == 'ok'
        if good and v == 'late-marker' and f == OBJ:
            r = yield ('create', DIRTY)
            if r[0] not in ('ok', 'eexist'): return
        if good:
            r = yield ('fsync', f); good = r[0] == 'ok'
        if not good:
            r = yield ('trunc', f, base)
            if r[0] != 'ok': return
            r = yield ('fsync', f)
            if r[0] != 'ok': return
            yield ('unlink', DIRTY)
            return
    yield ('ack', i)
    yield ('unlink', DIRTY)

# ---------------- exploration ----------------
def check(v, reqs, max_crash, max_fault, verbose=True):
    bad = [0]; runs = [0]; fast = [0]
    def report(msg, hist):
        bad[0] += 1
        if verbose and bad[0] <= 2:
            print('VIOLATION', v, msg)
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
        """Start a process: it serves request `nxt` (if any)."""
        batch = (nxt, reqs[nxt]) if nxt < len(reqs) else None
        go(fs, batch, nxt, [], issued, acked, crashes, faults, hist, last)
    def go(fs, batch, nxt, sends, issued, acked, crashes, faults, hist, last):
        call = advance(batch, sends)
        if call is None:   # the process exits; the next one starts after a kill or a crash
            runs[0] += 1
            n2 = nxt + 1 if batch is not None and nxt in issued else nxt
            if n2 < len(reqs): start(fs.copy(), n2, issued, acked, crashes, faults, hist + [('EXIT',)], last)
            elif batch is not None:   # after the last batch, one more process boots (a kill)
                start(fs.copy(), n2, issued, acked, crashes, faults, hist + [('EXIT+BOOT',)], last)
            if crashes > 0:
                for fs2 in power_loss(fs):
                    start(fs2, n2, issued, acked, crashes - 1, faults, hist + [('EXIT+POWER',)], last)
            return
        if call[0] == 'recovered':
            objs, recs = call[1], call[2]
            if sends and sends[-1] is not None and sends[-1][0] == 'enoent' and len(sends) == 3: fast[0] += 1
            cache = lambda n: fs.files[fs.ino(n)][1] if fs.ino(n) is not None else ()
            if not allowed(objs, recs, reqs, issued, acked):
                report('recovered %s %s, issued %s acked %s' % (objs, recs, issued, sorted(acked)), hist)
            elif tuple(objs[:len(last[0])]) != last[0] or tuple(recs[:len(last[1])]) != last[1]:
                report('unstable: %s %s after %s' % (objs, recs, last), hist)
            elif cache(OBJ) != frames(objs) or cache(LOG) != frames(recs):
                report('files %s %s, recovered %s %s' % (cache(OBJ), cache(LOG), objs, recs), hist)
            return go(fs, batch, nxt, sends + [None], issued, acked, crashes, faults, hist + [('recovered', recs)],
                      (tuple(objs), tuple(recs)))
        if call[0] == 'begin':
            return go(fs, batch, nxt, sends + [None], issued + [call[1]], acked, crashes, faults, hist + [call], last)
        if call[0] == 'ack':
            return go(fs, batch, nxt, sends + [None], issued, acked | {call[1]}, crashes, faults, hist + [call], last)
        if crashes > 0:   # a kill or a power loss before this call
            n2 = nxt + 1 if batch is not None and nxt in issued else nxt
            for fs2 in [fs.copy()] + power_loss(fs):
                start(fs2, n2, issued, acked, crashes - 1, faults, hist + [('CRASH',)], last)
        for res, fs2 in syscall(v, fs, call, faults):
            go(fs2, batch, nxt, sends + [res], issued, acked, crashes, faults - (res[0] in ('err', 'short')),
               hist + [(call, res)], last)
    start(FS(), 0, [], frozenset(), max_crash, max_fault, [], ((), ()))
    return bad[0], runs[0], fast[0]

if __name__ == '__main__':
    v = sys.argv[1] if len(sys.argv) > 1 else 'good'
    if v not in VARIANTS: sys.exit('unknown variant %r; one of %s' % (v, ', '.join(VARIANTS)))
    c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    f = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    reqs = [(((5,),), ((0, 5),)), (((6,),), ((0, 6), (1, 6))), (((7,), (8,)), ((0, 7),))][:n]
    bad, runs, fast = check(v, reqs, c, f)
    print(v, 'crashes', c, 'faults', f, 'batches', n, 'violations', bad, 'executions', runs, 'fast-path reports', fast)
