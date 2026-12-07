"""Brute-force the crash model (T10) against Mochi's WAL protocol.

FS MODEL (Ferrite-style, one directory).
  Directory: durable entries (name -> inode), cached entries, pending dir ops.
  File: durable bytes, cached bytes (what reads see), pending ops since the
  last fsync: ('w', off, data) positional writes and ('t', n) truncates.
  * write may succeed, write a strict prefix (short write), or fail (no effect).
  * read, create, trunc, rename, fsync, fsyncdir may fail with no effect,
    except fsync/fsyncdir: on failure the kernel persists *some* prefix of the
    pending ops and drops the rest (Linux after EIO: pages marked clean, the
    cache keeps the new data, a later fsync reports success: "fsyncgate").
  * Crash relation: Crash s s' iff s' = s (the process is killed; the page
    cache survives) or a power loss: each file's durable bytes get a prefix of
    its pending ops, the last one possibly torn (a write persists a prefix of
    its bytes; a truncate is atomic); the directory likewise; the cache becomes
    the durable state; files with no durable name are gone.
  Assumptions: per-file (and per-directory) ops persist in order; nothing
  orders different files; a torn write persists a prefix of its bytes.

PROGRAMS. A node runs one boot program; after every crash it restarts it
(Perennial's RealCrashNsteps). boot = recover; then serve requests in order.
A request is a batch: objects (payloads) and log records. Ack = the store tells
the client its batch is durable.

T10. Whenever recovery finishes, over the issued batches in issue order, the
recovered objects are concat_i take q_i objs_i and the recovered records
concat_i take p_i recs_i, where an acked batch is whole and a batch with any
record recovered has all its objects (see `allowed`).

Usage: crash_check.py VARIANT [crashes] [faults] [requests (1-3)]
VARIANTS: good, shell (today's mochi: append, no fsync; recover rewrites the
file), fsync-order (log fsynced before objects), no-repair (continue after a
failed commit), inplace (recovery rewrites each file in place, truncates, fsyncs it, and
fsyncs the directory), no-rewrite (inplace without the rewrite),
no-dirsync (good, without the final directory fsync),
truncate-recover (recover by rewriting with a truncate to 0 first).

Head checkpoint (`Ckpt.lean`): crash_check.py ckpt [crashes] [faults] [writes (1-3)]
checks `ckpt_atomic`; ckpt-badinit adds the clean initial states the statement
admits but the protocol cannot handle; ckpt-nosync, ckpt-inplace are broken
variants.
"""
import sys, itertools, os
STABLE = os.environ.get('STABLE') == '1'   # also check each recovery extends the previous one

# ---------------- frames ----------------
def frame(p):  # length, payload, checksum
    return (len(p),) + tuple(p) + ((sum(p) * 7 + len(p)) % 251,)
def frames(ps): return tuple(b for p in ps for b in frame(p))
def read_frames(b):
    ps, i = [], 0
    while i < len(b):
        n = b[i]
        if i + 1 + n + 1 > len(b): break
        p = b[i+1:i+1+n]
        if b[i+1+n] != (sum(p) * 7 + n) % 251: break
        ps.append(p); i += n + 2
    return ps, i   # payloads, valid length

# ---------------- FS ----------------
def apply_op(b, op):
    if op[0] == 'w':
        _, off, d = op
        b = b + (0,) * max(0, off - len(b))
        return b[:off] + d + b[off + len(d):]
    return b[:op[1]]
def apply_ops(b, ops):
    for o in ops: b = apply_op(b, o)
    return b
def partials(b, ops):
    """Every durable result of persisting a prefix of ops, the last possibly torn."""
    out = set()
    for k in range(len(ops) + 1):
        base = apply_ops(b, ops[:k]); out.add(base)
        if k < len(ops) and ops[k][0] == 'w':
            _, off, d = ops[k]
            for j in range(1, len(d)): out.add(apply_op(base, ('w', off, d[:j])))
    return sorted(out)
def dir_apply(ents, ops):
    ents = dict(ents)
    for o in ops:
        if o[0] == 'c': ents[o[1]] = o[2]
        elif o[0] == 'r':
            if o[1] in ents: ents[o[2]] = ents.pop(o[1])
    return tuple(sorted(ents.items()))
def dir_partials(ents, ops):
    return sorted({dir_apply(ents, ops[:k]) for k in range(len(ops) + 1)})

class FS:
    def __init__(s):
        s.ddur, s.dcache, s.dpend = (), (), ()
        s.files = {}   # ino -> (dur, cache, pend)
        s.next = 0
    def copy(s):
        t = FS(); t.ddur, t.dcache, t.dpend, t.files, t.next = s.ddur, s.dcache, s.dpend, dict(s.files), s.next
        return t
    def ino(s, name): return dict(s.dcache).get(name)

def syscall(fs, call, faults_left):
    """List of (result, fs') for every allowed outcome. Failures cost one fault."""
    op = call[0]; outs = []
    fail = lambda: [(('err',), fs.copy())] if faults_left > 0 else []
    if op == 'read':
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())]
        return [(('ok', fs.files[i][1]), fs.copy())] + fail()
    if op == 'create':
        if fs.ino(call[1]) is not None: return [(('eexist',), fs.copy())]
        t = fs.copy(); i = t.next; t.next += 1
        t.files[i] = ((), (), ()); t.dcache = dir_apply(t.dcache, [('c', call[1], i)])
        t.dpend = t.dpend + (('c', call[1], i),)
        return [(('ok',), t)] + fail()
    if op == 'rename':
        if fs.ino(call[1]) is None: return [(('enoent',), fs.copy())]
        t = fs.copy(); o = ('r', call[1], call[2])
        t.dcache = dir_apply(t.dcache, [o]); t.dpend = t.dpend + (o,)
        return [(('ok',), t)] + fail()
    if op in ('write', 'append', 'trunc'):
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())]
        dur, cache, pend = fs.files[i]
        if op == 'trunc':
            t = fs.copy(); o = ('t', call[2])
            t.files[i] = (dur, apply_op(cache, o), pend + (o,))
            return [(('ok',), t)] + fail()
        off, d = (len(cache), call[2]) if op == 'append' else (call[2], call[3])
        for j in range(len(d) + 1):
            if j < len(d) and faults_left == 0: continue
            t = fs.copy(); o = ('w', off, d[:j])
            t.files[i] = (dur, apply_op(cache, o), pend + ((o,) if j else ()))
            outs.append((('ok', j) if j == len(d) else ('short', j), t))
        return outs + fail()
    if op == 'fsync':
        i = fs.ino(call[1])
        if i is None: return [(('enoent',), fs.copy())]
        dur, cache, pend = fs.files[i]
        t = fs.copy(); t.files[i] = (apply_ops(dur, pend), cache, ()); outs = [(('ok',), t)]
        if faults_left > 0:
            for p in partials(dur, pend):
                t = fs.copy(); t.files[i] = (p, cache, ()); outs.append((('err',), t))
        return outs
    if op == 'fsyncdir':
        t = fs.copy(); t.ddur = dir_apply(fs.ddur, fs.dpend); t.dpend = (); outs = [(('ok',), t)]
        if faults_left > 0:
            for p in dir_partials(fs.ddur, fs.dpend):
                t = fs.copy(); t.ddur = p; t.dpend = (); outs.append((('err',), t))
        return outs
    raise ValueError(call)

def power_loss(fs):
    """All states a power loss can leave."""
    res = []
    for d in dir_partials(fs.ddur, fs.dpend):
        live = sorted({i for _, i in d})
        for combo in itertools.product(*[partials(fs.files[i][0], fs.files[i][2]) for i in live]):
            t = FS(); t.ddur = t.dcache = d; t.next = fs.next
            t.files = {i: (b, b, ()) for i, b in zip(live, combo)}
            res.append(t)
    return res

# ---------------- the protocol ----------------
OBJ, LOG = 'objects', 'log'

def recover(v):
    """Generator: yields syscalls, receives results; returns {file: (payloads, valid length)}
    or None (exit after a failure)."""
    cs = {}
    for f in (OBJ, LOG):
        r = yield ('read', f)
        if r[0] == 'enoent':
            r = yield ('create', f)
            if r[0] != 'ok': return None
            cs[f] = ()
        elif r[0] != 'ok': return None
        else: cs[f] = r[1]
    # inplace: a name we see in the cache may not be durable (we may be
    # restarting after a kill that followed an unsynced create).
    if v in ('inplace', 'no-rewrite'):
        r = yield ('fsyncdir',)
        if r[0] != 'ok': return None
    out = {}
    for f in (OBJ, LOG):
        c = cs[f]
        ps, n = read_frames(c)
        if v in ('shell', 'truncate-recover'):
            # today's `mochi recover`: write the valid frames over the file
            r = yield ('trunc', f, 0)
            if r[0] != 'ok': return None
            r = yield ('write', f, 0, c[:n])
            if r[0] != 'ok': return None
            if v == 'truncate-recover':
                r = yield ('fsync', f)
                if r[0] != 'ok': return None
        elif v in ('inplace', 'no-rewrite'):
            if v != 'no-rewrite' and n:
                r = yield ('write', f, 0, c[:n])
                if r[0] != 'ok': return None
            r = yield ('trunc', f, n)
            if r[0] != 'ok': return None
            r = yield ('fsync', f)
            if r[0] != 'ok': return None
        else:
            # copy the valid prefix to f.tmp, make it durable, rename it over f:
            # every recovery puts a fresh data write and a fresh rename in flight,
            # so neither a lost data write nor a lost directory entry (both
            # possible after a failed fsync) can survive a successful recovery
            t = f + '.tmp'
            r = yield ('create', t)
            if r[0] == 'eexist':
                r = yield ('trunc', t, 0)
            if r[0] != 'ok': return None
            r = yield ('write', t, 0, c[:n])
            if r[0] != 'ok': return None
            r = yield ('fsync', t)
            if r[0] != 'ok': return None
            r = yield ('rename', t, f)
            if r[0] != 'ok': return None
    if v not in ('shell', 'truncate-recover', 'inplace', 'no-rewrite', 'no-dirsync'):
        r = yield ('fsyncdir',)
        if r[0] != 'ok': return None
    for f in (OBJ, LOG):
        out[f] = read_frames(cs[f])
    return out

def serve(v, out, reqs, start, ack):
    """Serve requests from index `start`; `ack(i)` records an acknowledgement."""
    lo, ll = out[OBJ][1], out[LOG][1]
    def repair(f, n):
        r = yield ('trunc', f, n)
        if r[0] != 'ok': return False
        r = yield ('fsync', f)
        return r[0] == 'ok'
    for i in range(start, len(reqs)):
        yield ('begin', i)
        os_, rs = reqs[i]
        bo, bl = frames(os_), frames(rs)
        steps = [(OBJ, bo), (LOG, bl)] if v != 'fsync-order' else [(LOG, bl), (OBJ, bo)]
        ok = True
        for f, b in steps:
            base = lo if f == OBJ else ll
            r = yield ('append', f, b)
            good = r[0] == 'ok'
            if good and v != 'shell':
                r = yield ('fsync', f); good = r[0] == 'ok'
            if not good:
                ok = False
                if v in ('no-repair', 'shell'): break
                if not (yield from repair(f, base)): return   # exit; the node restarts
                break
            if f == OBJ: lo += len(b)
            else: ll += len(b)
        if ok:
            if v == 'fsync-order':   # wrong order: both appended, then fsyncs
                pass
            yield ('ack', i)

def boot(v, reqs, start):
    out = yield from recover(v)
    if out is None: return
    yield ('recovered', out)
    yield from serve(v, out, reqs, start, None)

# ---------------- exploration ----------------
def allowed(objs, recs, reqs, issued, acked):
    """T10 as stated in Lean (`Mochi.Crash.Allowed`): over the issued batches in
    order, the recovered objects are concat_i take q_i objs_i and the records
    concat_i take p_i recs_i, where an acked batch is whole (q_i, p_i full) and
    a batch with any record recovered has all its objects (p_i > 0 -> q_i full)."""
    def go(k, os, rs):
        if k == len(issued): return not os and not rs
        bo, br = reqs[issued[k]]
        full = issued[k] in acked
        for p in ([len(br)] if full else range(len(br) + 1)):
            if tuple(rs[:p]) != tuple(br[:p]): continue
            for q in ([len(bo)] if full or p > 0 else range(len(bo) + 1)):
                if tuple(os[:q]) == tuple(bo[:q]) and go(k + 1, os[q:], rs[p:]): return True
        return False
    return go(0, list(objs), list(recs))

def advance(v, reqs, start, sends):
    """Replay a fresh boot generator through `sends`; return its next call, or
    None when it has stopped. (Generators cannot be forked, so every branch
    replays from the start of its generation.)"""
    g = boot(v, reqs, start)
    try:
        call = next(g)
        for x in sends: call = g.send(x)
        return call
    except StopIteration:
        return None

def check(v, reqs, max_crash=2, max_fault=1, verbose=True):
    bad = [0]; runs = [0]
    def report(msg, hist):
        bad[0] += 1
        if verbose and bad[0] <= 2:
            print('VIOLATION', v, msg)
            for h in hist: print('   ', h)
    def restart(fs, start, issued, acked, crashes, faults, hist, why, last):
        """The node restarts boot after a kill (cache kept) or a power loss."""
        nxt = max(issued[-1] + 1 if issued else 0, start)
        for fs2 in [fs.copy()] + power_loss(fs):
            gen_(fs2, nxt, [], issued, acked, crashes - 1, faults,
                 hist + [(why, 'kill' if fs2.files == fs.files and fs2.dcache == fs.dcache else 'power')], last)
    def gen_(fs, start, sends, issued, acked, crashes, faults, hist, last=((), ())):
        call = advance(v, reqs, start, sends)
        if call is None:
            runs[0] += 1
            if crashes > 0: restart(fs, start, issued, acked, crashes, faults, hist, 'STOP+CRASH', last)
            return
        if call[0] == 'recovered':
            out = call[1]
            recs, objs = out[LOG][0], out[OBJ][0]
            # the files now hold exactly the recovered frames (what `mochi recover` specifies)
            cache = lambda n: fs.files[fs.ino(n)][1] if fs.ino(n) is not None else ()
            if v == 'good' and (cache(OBJ) != frames(objs) or cache(LOG) != frames(recs)):
                report('files after recovery %s %s, recovered %s %s' % (cache(OBJ), cache(LOG), objs, recs), hist)
            if not allowed(objs, recs, reqs, issued, acked):
                report('recovered objects %s records %s, issued %s, acked %s' % (objs, recs, issued, sorted(acked)), hist)
            elif STABLE and (tuple(objs[:len(last[0])]) != last[0] or tuple(recs[:len(last[1])]) != last[1]):
                report('unstable: recovered %s %s after earlier %s' % (objs, recs, last), hist)
            return gen_(fs, start, sends + [None], issued, acked, crashes, faults, hist + [('recovered', recs)],
                        (tuple(objs), tuple(recs)))
        if call[0] == 'begin':
            return gen_(fs, start, sends + [None], issued + [call[1]], acked, crashes, faults, hist + [call], last)
        if call[0] == 'ack':
            return gen_(fs, start, sends + [None], issued, acked | {call[1]}, crashes, faults, hist + [call], last)
        if crashes > 0:   # a crash may happen before any syscall
            restart(fs, start, issued, acked, crashes, faults, hist, 'CRASH', last)
        for res, fs2 in syscall(fs, call, faults):
            f2 = faults - (res[0] in ('err', 'short'))
            gen_(fs2, start, sends + [res], issued, acked, crashes, f2, hist + [(call, res)], last)
    gen_(FS(), 0, [], [], frozenset(), max_crash, max_fault, [])
    return bad[0], runs[0]

# ---------------- the head checkpoint (Ckpt.lean) ----------------
HEAD, HTMP = 'head', 'head.tmp'

def ckpt_boot(v, writes, start):
    """`ckNode` (v = 'ckpt'): take the next write, then create-or-truncate
    head.tmp, write it in full, fsync, rename over head, fsyncdir; stop on any
    failure. 'ckpt-nosync' drops the fsync; 'ckpt-inplace' truncates and writes
    head itself."""
    for i in range(start, len(writes)):
        b = writes[i]
        yield ('begin', i)
        f = HEAD if v == 'ckpt-inplace' else HTMP
        r = yield ('create', f)
        if r[0] == 'eexist':
            r = yield ('trunc', f, 0)
        if r[0] != 'ok': return
        r = yield ('write', f, 0, b)
        if r[0] != 'ok': return
        if v != 'ckpt-nosync':
            r = yield ('fsync', f)
            if r[0] != 'ok': return
        if v != 'ckpt-inplace':
            r = yield ('rename', HTMP, HEAD)
            if r[0] != 'ok': return
        r = yield ('fsyncdir',)
        if r[0] != 'ok': return
        yield ('done', i)

def ckpt_inits(bad):
    """Clean initial file systems: no head; head; head and a stale head.tmp.
    With `bad`, also two clean states `ckpt_atomic` admits that the protocol
    cannot handle: `next` naming head's inode, and head.tmp linked to head."""
    def mk(ents, files, nxt):
        fs = FS(); fs.ddur = fs.dcache = tuple(sorted(ents))
        fs.files = {i: (b, b, ()) for i, b in files.items()}; fs.next = nxt
        return fs
    out = [('empty', FS()),
           ('head', mk([(HEAD, 0)], {0: (9, 9)}, 1)),
           ('head+tmp', mk([(HEAD, 0), (HTMP, 1)], {0: (9, 9), 1: (8,)}, 2))]
    if bad:
        out += [('next-reuses-head', mk([(HEAD, 0)], {0: (9, 9)}, 0)),
                ('tmp-linked-to-head', mk([(HEAD, 0), (HTMP, 0)], {0: (9, 9)}, 1))]
    return out

def ckpt_check(v, writes, max_crash, max_fault, bad_inits=False, verbose=True):
    """`ckpt_atomic`: at every point, and after every crash from it, a read of
    head sees its initial contents or one of the begun writes, in full."""
    bad = [0]; runs = [0]; points = [0]
    def read_head(fs):
        i = fs.ino(HEAD)
        return None if i is None else fs.files[i][1]
    def advance(start, sends):
        g = ckpt_boot(v, writes, start)
        try:
            call = next(g)
            for x in sends: call = g.send(x)
            return call
        except StopIteration:
            return None
    def gen_(fs, start, sends, begun, crashes, faults, hist, init, name):
        points[0] += 1
        okv = lambda x: x == init or x in [writes[i] for i in begun]
        crashed = [fs.copy()] + power_loss(fs)
        bads = [('now', read_head(fs))] if not okv(read_head(fs)) else []
        bads += [('after power loss', read_head(f2)) for f2 in crashed[1:] if not okv(read_head(f2))]
        if bads:
            bad[0] += 1
            if verbose and bad[0] <= 2:
                print('VIOLATION', v, 'init', name, bads[0], 'begun', [writes[i] for i in sorted(begun)])
                for h in hist: print('   ', h)
        call = advance(start, sends)
        if crashes > 0:   # a crash at any point; the node restarts idle on the next write
            nxt = max(begun) + 1 if begun else start
            for f2 in crashed:
                gen_(f2, nxt, [], begun, crashes - 1, faults,
                     hist + [('CRASH', 'kill' if f2 is crashed[0] else 'power')], init, name)
        if call is None:
            runs[0] += 1; return
        if call[0] in ('begin', 'done'):
            b2 = begun | {call[1]} if call[0] == 'begin' else begun
            return gen_(fs, start, sends + [None], b2, crashes, faults, hist + [call], init, name)
        for res, fs2 in syscall(fs, call, faults):
            f2 = faults - (res[0] in ('err', 'short'))
            gen_(fs2, start, sends + [res], begun, crashes, f2, hist + [(call, res)], init, name)
    for name, fs in ckpt_inits(bad_inits):
        gen_(fs, 0, [], frozenset(), max_crash, max_fault, [], read_head(fs), name)
    return bad[0], runs[0], points[0]

if __name__ == '__main__':
    v = sys.argv[1] if len(sys.argv) > 1 else 'good'
    if v.startswith('ckpt'):
        # ckpt, ckpt-badinit (also the clean states the statement admits but
        # the protocol cannot handle), ckpt-nosync, ckpt-inplace
        if v not in ('ckpt', 'ckpt-badinit', 'ckpt-nosync', 'ckpt-inplace'): sys.exit('unknown variant %r' % v)
        c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        f = int(sys.argv[3]) if len(sys.argv) > 3 else 1
        writes = [(1, 2), (3,), (4, 5, 6)][:int(sys.argv[4]) if len(sys.argv) > 4 else 2]
        prog = 'ckpt' if v == 'ckpt-badinit' else v
        bad, runs, pts = ckpt_check(prog, writes, c, f, v == 'ckpt-badinit')
        print(v, 'crashes', c, 'faults', f, 'writes', len(writes), 'violations', bad,
              'executions', runs, 'points', pts)
        sys.exit(0)
    VARIANTS = ('good', 'shell', 'truncate-recover', 'fsync-order', 'no-repair', 'inplace', 'no-rewrite', 'no-dirsync')
    if v not in VARIANTS: sys.exit('unknown variant %r; one of %s' % (v, ', '.join(VARIANTS)))
    c = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    f = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    reqs = [(((5,),), ((0, 5),)), (((6,),), ((0, 6), (1, 6))), (((7,), (8,)), ((0, 7),))][:int(sys.argv[4]) if len(sys.argv) > 4 else 2]
    bad, runs = check(v, reqs, c, f)
    print(v, 'crashes', c, 'faults', f, 'violations', bad, 'executions', runs)
