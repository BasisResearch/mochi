"""Regenerate spec/Mochi/Tree/DiffTests.lean: Lean's executable spec and
flattening must both match the Python spec on forked histories."""
import random, sys, tree_check as T
from tree_wild import wild
def par(p): return '.root' if p == T.R else '(.inode %d)' % p
def op(o):
    r = o.raw
    if r[0] == 'mk': raw = '.mk %s "%s" .%s' % (par(r[1]), r[2], 'dir' if r[3] == 'd' else 'file')
    elif r[0] == 'mv': raw = '.mv %d %s "%s"' % (r[1], par(r[2]), r[3])
    else: raw = '.rm %d' % r[1]
    return '⟨%d, %s, %s⟩' % (o.id, raw, sorted(o.past))
def support(ops):
    out = []
    for o in ops:
        if T.inode(o) not in out: out.append(T.inode(o))
    return out
def tree(t, ops):
    if t is None: return 'none'
    d = {f: (p, n) for f, p, n in t}
    return 'some [%s]' % ', '.join('(%d, %s, "%s")' % (f, par(d[f][0]), d[f][1]) for f in support(ops) if f in d)
rng = random.Random(11)
out = ['import Mochi.Tree.Graph', '', 'namespace Mochi.Tree.DiffTests', 'open Mochi.Tree', '']
n = clean = 0
while n < int(sys.argv[1]):
    ops = T.forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 4)) if n % 3 else wild(rng, rng.randrange(1, 6))
    if len(ops) > 6: continue
    s = T.spec(ops); assert s == T.rep(ops)
    lst = '[' + ', '.join(op(o) for o in ops) + ']'
    out.append('#guard treeFlatten %s == %s' % (lst, tree(s, ops)))
    out.append('#guard specDenote %s == %s' % (lst, tree(s, ops)))
    out.append('#guard (specResults %s).length == %d' % (lst, len(T.results(ops))))
    n += 1; clean += s is not None
out.append('end Mochi.Tree.DiffTests')
open('../spec/Mochi/Tree/DiffTests.lean', 'w').write('\n'.join(out) + '\n')
print(n, 'cases,', clean, 'clean')
