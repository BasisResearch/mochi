"""Replay one scripted execution of crash_swap_check.py's protocol and model.

`proc` runs one process: every system call takes its success outcome unless
`pick(call, outcomes)` chooses another; the process is crashed before the first
call for which `crash_before(call, n)` holds (n counts calls of that kind).
Usage: crash_swap_replay.py PLATFORM VARIANT
"""
import sys
from crash_swap_check import FS, syscall, power_loss, process, M, OBJ, LOG, DIRTY, DONE
from crash_check import allowed

reqs = [(((5,),), ((0, 5),)), (((6,),), ((0, 6),))]

class World:
    def __init__(s, plat, v):
        s.plat, s.v = plat, v
        s.fs = FS(); s.issued = []; s.acked = set(); s.nxt = 0; s.ok = True
    def proc(s, name, batch=False, crash_before=lambda c, n: False, pick=lambda c, outs: None):
        print(name)
        b = (s.nxt, reqs[s.nxt]) if batch else None
        g = s.v and process(s.v, b); call = next(g); seen = {}
        while True:
            if call[0] == 'recovered':
                objs, recs = call[1], call[2]
                good = allowed(objs, recs, reqs, s.issued, s.acked)
                print('  recovered (%s): objects %s records %s; issued %s acked %s %s'
                      % (call[3], objs, recs, s.issued, sorted(s.acked), 'ok' if good else 'VIOLATION'))
                s.ok &= good; res = None
            elif call[0] == 'begin': s.issued.append(call[1]); res = None
            elif call[0] == 'ack': s.acked.add(call[1]); print('  ack', call[1]); res = None
            else:
                key = call[:3]
                n = seen.get(key, 0); seen[key] = n + 1
                if crash_before(call, n):
                    print('  crash before', call); break
                outs = syscall(s.plat, s.fs, call, 1)
                o = pick(call, outs) or next((x for x in outs if x[0][0] == 'ok'), outs[0])
                res, s.fs = o
                print('   ', call[:3], '->', res[0])
            try: call = g.send(res)
            except StopIteration: print('  exit'); break
        if b is not None and s.nxt in s.issued: s.nxt += 1
    def power(s, choose):
        cands = power_loss(s.fs)
        pick = [f for f in cands if choose(f)]
        print('POWER LOSS (%d of %d states match)' % (len(pick), len(cands)))
        s.fs = pick[0]
        print('  durable parent:', s.fs.pdur)

def scenario(plat, v):
    w = World(plat, v)
    # P1: create the store, serve batch 0; killed before removing the marker
    w.proc('P1', batch=True, crash_before=lambda c, n: c[:3] == ('unlink', M, DIRTY) and n == 1)
    # P2: recover (s1), swap, sync; killed before removing the marker
    w.proc('P2', crash_before=lambda c, n: c[:3] == ('unlink', M, DIRTY))
    # P3: recover (s2): the parent fsync fails after persisting mkdir s2 and mv .mochi o2
    def p3(c, outs):
        if c[0] == 'fsyncparent':
            for res, f in outs:
                if res[0] == 'err' and dict(f.pdur).get('s2') is not None and M not in dict(f.pdur) and (plat != 'macos' or f.ppend == ()):
                    return (res, f)
    w.proc('P3', pick=p3)
    # P4: recover (s3), swap, clean up; serve batch 1; killed before removing the marker
    w.proc('P4', batch=True, crash_before=lambda c, n: c[:3] == ('unlink', M, DIRTY) and n == 1)
    # P5: recover (s1 again); power lost after mv .mochi o1 persisted, before mv s1 .mochi
    w.proc('P5', crash_before=lambda c, n: c[0] == 'fsyncparent')
    # every power-loss state at this point, then P6
    import copy, io, contextlib
    states = power_loss(w.fs); bad = 0
    for f in states:
        w2 = copy.copy(w); w2.fs = f; w2.issued = list(w.issued); w2.acked = set(w.acked); w2.ok = True
        out = io.StringIO()
        with contextlib.redirect_stdout(out): w2.proc('P6')
        if not w2.ok:
            bad += 1
            if bad == 1: print('POWER LOSS, durable parent', f.pdur); print(out.getvalue())
    print('power-loss states', len(states), 'violating', bad)
    return w.ok and bad == 0

if __name__ == '__main__':
    plat = sys.argv[1] if len(sys.argv) > 1 else 'macos'
    v = sys.argv[2] if len(sys.argv) > 2 else 'good'
    print('RESULT', plat, v, 'ok' if scenario(plat, v) else 'VIOLATION')
