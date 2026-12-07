import random, sys, lines_bruteforce as L, nd_check as N
def forked_history(rng, base=4, n_agents=3, extra=4):
    ops, nid = [], 0
    seen = set()
    def mk(raw, past):
        nonlocal nid
        o = L.Op(nid, raw, past); nid += 1; ops.append(o); return o
    doc = []
    for _ in range(base):  # one agent builds a base doc sequentially
        i = rng.randrange(len(doc) + 1)
        u = doc[i-1] if i > 0 else L.START; d = doc[i] if i < len(doc) else L.END
        o = mk(('ins', 'L%d' % nid, u, d), set(seen)); seen.add(o.id); doc.insert(i, o.raw[1])
    views = [set(seen) for _ in range(n_agents)]
    for _ in range(extra):
        a = rng.randrange(n_agents)
        if rng.random() < 0.3: views[a] |= views[rng.randrange(n_agents)]
        local = [o for o in ops if o.id in views[a]]
        r = N.denotes(local)
        if len(r) != 1: continue
        doc = list(next(iter(r)))
        if doc and rng.random() < 0.45:
            raw = ('del', rng.choice(doc))
        else:
            i = rng.randrange(len(doc) + 1)
            raw = ('ins', 'L%d' % nid, doc[i-1] if i > 0 else L.START, doc[i] if i < len(doc) else L.END)
        o = mk(raw, set(views[a])); views[a].add(o.id)
    return ops
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); mism = 0; st = {'clean':0,'conflict':0}
    for t in range(int(sys.argv[2])):
        ops = forked_history(rng, base=rng.randrange(2, 5), extra=rng.randrange(2, 5))
        r = N.denotes(ops); g = L.graggle(ops)
        s = next(iter(r)) if len(r) == 1 else None
        st['clean' if s is not None else 'conflict'] += 1
        if s != g:
            mism += 1
            if mism <= 3:
                print('MISMATCH spec=', s, r, 'graggle=', g)
                for o in ops: print('   ', o.id, o.raw, sorted(o.past))
    print('seed', sys.argv[1], 'mismatch', mism, st)
