import itertools, random, sys, lines_bruteforce as L
START, END = L.START, L.END

def apply(op, doc):
    if op[0] == 'ins':
        _, c, u, d = op
        if c in doc: return None
        full = [START] + doc + [END]
        if u not in full or d not in full: return None
        i = full.index(u)
        if i + 1 >= len(full) or full[i+1] != d: return None
        return doc[:i] + [c] + doc[i:]
    _, x = op
    return [y for y in doc if y != x]

def zombie(ops):
    for o in ops:
        if o.raw[0] != 'del': continue
        x = o.raw[1]
        for p in ops:
            if p.raw[0] == 'ins' and p.raw[3] == x and not L.hb(p, o):
                if not any(q.raw == ('del', x) and L.hb(p, q) for q in ops):
                    return True
    return False

def run(s):
    doc = []
    for o in s:
        doc = apply(o.raw, doc)
        if doc is None: return None
    return doc

def denotes(ops):
    if zombie(ops): return set()
    res = set()
    for p in itertools.permutations(ops):
        if all(not L.hb(p[j], p[i]) for i in range(len(p)) for j in range(i+1, len(p))):
            r = run(p)
            if r is not None: res.add(tuple(r))
    return res

L.apply = apply; L.denotes = denotes
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for seed in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3):
        rng = random.Random(seed); mism = nonu = 0; st = {'clean':0,'conflict':0}
        for t in range(3000):
            ops = L.random_history(rng, n_agents=3, n_ops=n)
            dn = denotes(ops); g = L.graggle(ops)
            if len(dn) > 1:
                nonu += 1
                if nonu < 3: print('NONUNIQUE', dn, [(o.id,o.raw,sorted(o.past)) for o in ops])
            s = next(iter(dn)) if len(dn)==1 else None
            st['clean' if s is not None else 'conflict'] += 1
            if s != g:
                mism += 1
                if mism <= 3:
                    print('MISMATCH serial=', s, 'graggle=', g)
                    for o in ops: print('   ', o.id, o.raw, sorted(o.past))
        print('n', n, 'seed', seed, 'mismatch', mism, 'nonunique', nonu, st)
