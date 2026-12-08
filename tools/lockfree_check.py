#!/usr/bin/env python3
"""Brute-force evidence for the lock-free read (spec/Mochi/Crash/LockFree.lean).

A writer (`walNext`'s serve loop, as the mochid daemon runs it, with failures,
repairs, kills and the next boot's recovery) changes the store's files one
step at a time; appends become visible one byte at a time, as a concurrent
reader of a file being written may see them. A reader that does not hold the
lock reads the log, the objects, the marker and the log again, each read
seeing the files at some step, in that order. `lockFree` accepts or refuses
what it read.

Checked, over every writer scenario and every placement of the four reads:
  * an accepted read's log is the log at some instant up to the last read at
    which the marker was absent (a quiet state the store was really in, so
    every record in it is durable and stays);
  * every record in it has its object in the accepted objects;
  * the accepted files have no torn tail.
Variants that must fail: `no-marker` (skip the marker), `no-reread` (skip the
second log read), `objects-first` (read the objects before the log).

Usage: tools/lockfree_check.py [variant]
"""
import itertools, sys

# frames: [2, kind, id, chk]; kind 1 = object, 2 = record (refers to object id)
def frame(kind, i):
    return [2, kind, i, (kind * 7 + i * 3 + 1) % 256]

def readframes(b):
    out, k = [], 0
    while k + 4 <= len(b) and b[k] == 2 and b[k + 3] == (b[k + 1] * 7 + b[k + 2] * 3 + 1) % 256:
        out.append((b[k + 1], b[k + 2])); k += 4
    return out, b[k:]

def valid(b):
    fs, _ = readframes(b)
    return [x for (k, i) in fs for x in frame(k, i)]

def lockfree(l1, o, m, l2, variant):
    if variant != "no-marker" and m:
        return None
    if variant != "no-reread" and l1 != l2:
        return None
    if valid(l1) != l1:
        return None
    return valid(o), l1

# A batch: objects (ids) and records (each refers to an object id of its batch).
# Each writer step yields the state (objects, log, marker).
def writer(batches, faults):
    O, L, mark = [], [], False
    yield (tuple(O), tuple(L), mark)
    for b, fault in zip(batches, faults):
        objs, recs = b
        lo, ll = len(O), len(L)
        mark = True; yield (tuple(O), tuple(L), mark)
        ob = [x for i in objs for x in frame(1, i)]
        rb = [x for i in recs for x in frame(2, i)]
        # objects, byte by byte
        stop = len(ob) if fault[0] != "objfail" else fault[1] % (len(ob) + 1)
        for x in ob[:stop]:
            O.append(x); yield (tuple(O), tuple(L), mark)
        if fault[0] == "crash-obj":
            # killed here (fault[1] bytes written), then the next boot recovers
            del O[lo + fault[1] % (len(ob) + 1):]
            yield (tuple(O), tuple(L), mark)
            O[:] = valid(O); yield (tuple(O), tuple(L), mark)
            L[:] = valid(L); yield (tuple(O), tuple(L), mark)
            mark = False; yield (tuple(O), tuple(L), mark)
            continue
        if fault[0] in ("objfail", "osyncfail"):
            del O[lo:]; yield (tuple(O), tuple(L), mark)        # repair: truncate to durable length
            mark = False; yield (tuple(O), tuple(L), mark)      # unmark; the daemon stops and restarts
            continue
        stop = len(rb) if fault[0] != "recfail" else fault[1] % (len(rb) + 1)
        for x in rb[:stop]:
            L.append(x); yield (tuple(O), tuple(L), mark)
        if fault[0] == "crash-rec":
            del L[ll + fault[1] % (len(rb) + 1):]
            yield (tuple(O), tuple(L), mark)
            O[:] = valid(O); yield (tuple(O), tuple(L), mark)
            L[:] = valid(L); yield (tuple(O), tuple(L), mark)   # recovery keeps whole records (T10: take p)
            mark = False; yield (tuple(O), tuple(L), mark)
            continue
        if fault[0] in ("recfail", "lsyncfail"):
            del L[ll:]; yield (tuple(O), tuple(L), mark)
            mark = False; yield (tuple(O), tuple(L), mark)
            continue
        mark = False; yield (tuple(O), tuple(L), mark)           # ack, unmark

FAULTS = [("ok", 0), ("objfail", 3), ("osyncfail", 0), ("recfail", 2), ("recfail", 5),
          ("lsyncfail", 0), ("crash-obj", 2), ("crash-rec", 4), ("crash-rec", 6)]
BATCHES = [((1,), (1, 1)), ((2, 3), (2, 3))]

def check(variant):
    bad = 0; accepted = 0; n = 0
    for faults in itertools.product(FAULTS, repeat=len(BATCHES)):
        states = list(writer(BATCHES, faults))
        T = len(states)
        for t1, t2, t3, t4 in itertools.combinations_with_replacement(range(T), 4):
            n += 1
            if variant == "objects-first":
                o, l1 = states[t1][0], states[t2][1]
            else:
                l1, o = states[t1][1], states[t2][0]
            m, l2 = states[t3][2], states[t4][1]
            r = lockfree(list(l1), list(o), m, list(l2), variant)
            if r is None:
                continue
            accepted += 1
            co, cl = r
            quiet = any(not states[t][2] and list(states[t][1]) == cl for t in range(0, t4 + 1))
            objs = {i for (k, i) in readframes(co)[0]}
            recs = [i for (k, i) in readframes(cl)[0]]
            ok = quiet and all(i in objs for i in recs) and valid(co) == co and valid(cl) == cl
            if not ok:
                bad += 1
                if bad <= 3:
                    print(f"  {variant}: faults={faults} reads={(t1, t2, t3, t4)} log={cl} objs={co} quiet={quiet}")
    return n, accepted, bad

if __name__ == "__main__":
    variants = sys.argv[1:] or ["", "no-marker", "no-reread", "objects-first"]
    fail = False
    for v in variants:
        n, acc, bad = check(v)
        name = v or "lockFree"
        print(f"{name}: {n} reads, {acc} accepted, {bad} bad")
        if (v == "" and bad) or (v != "" and not bad):
            fail = True
    if fail:
        print("FAIL"); sys.exit(1)
    print("OK: lockFree accepts only quiet states with every record's object; each variant fails")
