#!/usr/bin/env python3
"""Brute-force check of the read-set slice (Mochi.Impl.ReadCapture.slice / sliceReadSet),
before proving it in Lean.

Part 1, the definition: for every event list over a small alphabet, every start mark and
barrier, `slice` (Lean's algorithm: the events before the first barrier mark, then those after
the last start mark among them) is the unique `s` with
    es = pre ++ s ++ post,
    no barrier mark in pre ++ s, post empty or headed by a barrier mark,
    no start mark in s, pre empty or ending in a start mark            (IsSlice)
and the read set is exactly the contributed paths of the slice's events.

Part 2, the protocol: random runs of workspaces being created, read by agents and by mochi,
landed (succeeding or failing), removed and re-created under the same name, with the log as
the capture writes it. Each successful land's read set must be exactly the files the
workspace's agents read since the workspace was created or last landed (the precise set);
today's whole-log read set is checked to be a superset (sound, imprecise).
"""
import itertools, random, sys

ROOT = "/r/ws/w"
PIDS = {1}  # mochi's pids


def is_mark(m, e):
    pid, ft, path = e
    return m is not None and ft == "f" and pid in PIDS and path == ROOT + "/" + m


def take_while(p, l):
    out = []
    for x in l:
        if not p(x):
            break
        out.append(x)
    return out


def slice_lean(start, barrier, es):
    t = take_while(lambda e: not is_mark(barrier, e), es)
    return list(reversed(take_while(lambda e: not is_mark(start, e), list(reversed(t)))))


def is_slice(start, barrier, es, i, j):
    pre, s, post = es[:i], es[i:j], es[j:]
    return (all(not is_mark(barrier, e) for e in pre + s)
            and (not post or is_mark(barrier, post[0]))
            and all(not is_mark(start, e) for e in s)
            and (not pre or is_mark(start, pre[-1])))


def relative(root, p):
    if not p.startswith(root + "/"):
        return None
    comps = [c for c in p[len(root) + 1:].split("/") if c]
    return tuple(comps) or None


def internal(q):
    return q[0] == ".git" or q[0].startswith(".mochi")


def contrib(e):
    pid, ft, path = e
    if ft == "f" and pid not in PIDS:
        q = relative(ROOT, path)
        if q is not None and not internal(q):
            return q
    return None


def read_set(es):
    out = []
    for e in es:
        q = contrib(e)
        if q is not None and q not in out:
            out.append(q)
    return out


def part1(maxlen):
    paths = [ROOT + "/a", ROOT + "/.mochi/created", ROOT + "/.mochi-barrier-1", ROOT + "/.mochi-barrier-2",
             "/r/ws/v/a"]
    events = [(pid, ft, p) for pid in (1, 2) for ft in ("f", "d") for p in paths]
    marks = [None, ".mochi/created", ".mochi-barrier-1"]
    n = 0
    for k in range(maxlen + 1):
        for es in itertools.product(events, repeat=k):
            es = list(es)
            for start in marks:
                for barrier in (".mochi-barrier-1", ".mochi-barrier-2"):
                    sl = slice_lean(start, barrier, es)
                    sols = [(i, j) for i in range(k + 1) for j in range(i, k + 1) if is_slice(start, barrier, es, i, j)]
                    assert len(sols) == 1, (es, start, barrier, sols)
                    i, j = sols[0]
                    assert es[i:j] == sl, (es, start, barrier, sl, sols)
                    rs = read_set(sl)
                    assert set(rs) == {contrib(e) for e in sl} - {None}
                    n += 1
    print(f"part 1: {n} (log, start, barrier) cases, slice = the unique IsSlice, read set = its contributions")


def part2(runs, steps, seed):
    rng = random.Random(seed)
    files = ["a", "b", "c"]
    stale_total = 0
    lands = 0
    for _ in range(runs):
        log = []          # (pid, ft, path)
        ws = None         # workspace state: None (absent) or dict(start=..., since=set)
        nonce = 0
        for _ in range(steps):
            op = rng.choice(["new", "read", "read", "read", "mochiread", "land", "land", "rm", "dirread"])
            if op == "new" and ws is None:
                # Agent.checkoutActs: writes .mochi/created (logged, by mochi), then .mochi/start
                log.append((1, "f", ROOT + "/.mochi/created"))
                log.append((1, "f", ROOT + "/.mochi/start"))
                for f in files:
                    log.append((1, "f", ROOT + "/" + f))
                ws = {"start": ".mochi/created", "since": set()}
            elif op == "read" and ws is not None:
                f = rng.choice(files)
                log.append((rng.choice([2, 3]), "f", ROOT + "/" + f))
                ws["since"].add((f,))
            elif op == "read":
                # a read of an earlier incarnation's leftovers / another workspace
                log.append((2, "f", "/r/ws/v/" + rng.choice(files)))
            elif op == "mochiread" and ws is not None:
                log.append((1, "f", ROOT + "/" + rng.choice(files)))       # mochi's walk
                log.append((1, "f", ROOT + "/.mochi/start"))              # mochi reads the start file
            elif op == "dirread" and ws is not None:
                log.append((2, "d", ROOT))
            elif op == "land" and ws is not None:
                nonce += 1
                barrier = f".mochi-barrier-1-{nonce}"
                log.append((1, "f", ROOT + "/" + barrier))                  # capturedReads' barrier
                log.append((1, "f", ROOT + "/.mochi/start"))               # then it reads .mochi/start
                start = ws["start"]  # what .mochi/start holds
                es = log
                # the barrier as the slice sees it
                def mark(m, e):
                    return e[1] == "f" and e[0] in PIDS and e[2] == ROOT + "/" + m
                t = take_while(lambda e: not mark(barrier, e), es)
                sl = list(reversed(take_while(lambda e: not mark(start, e), list(reversed(t)))))
                got = set(read_set(sl))
                assert got == ws["since"], (log, ws, got)
                whole = set(read_set(t))
                assert whole >= got
                stale_total += len(whole - got)
                for f in files:
                    log.append((1, "f", ROOT + "/" + f))                    # the land's walk
                if rng.random() < 0.7:
                    # landed: Agent.landWith writes .mochi/start = the barrier
                    log.append((1, "f", ROOT + "/.mochi/start"))
                    ws["start"] = barrier
                    ws["since"] = set()
                    lands += 1
                # failed: nothing written; the next land's slice still starts at the old mark
            elif op == "rm" and ws is not None:
                log.append((1, "d", ROOT))
                ws = None
    print(f"part 2: {runs} runs x {steps} steps, {lands} successful lands: each read set is exactly the "
          f"agent reads since creation/last land; the whole-log read set had {stale_total} extra paths")


if __name__ == "__main__":
    part1(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    part2(2000, 60, 13)
