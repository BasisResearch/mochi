import random, sys, lines_bruteforce as L, tomb_check as N
from nd_stress import forked_history
def anchor(a):
    if a == L.START: return 'start'
    if a == L.END: return 'stop'
    return '(atom %d)' % int(a[1:])
def op(o):
    if o.raw[0] == 'ins':
        return '⟨%d, .ins %s %s, %s⟩' % (o.id, anchor(o.raw[2]), anchor(o.raw[3]), sorted(o.past))
    return '⟨%d, .del %d, %s⟩' % (o.id, int(o.raw[1][1:]), sorted(o.past))
rng = random.Random(7)
lines = ['import Mochi.Lines.Graggle', '', 'namespace Mochi.Lines.DiffTests', 'open Mochi.Lines Anchor', '']
n = 0; clean = 0
while n < int(sys.argv[1]):
    ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 4))
    if len(ops) > 6: continue
    g = L.graggle(ops); r = N.results(ops)
    lst = '[' + ', '.join(op(o) for o in ops) + ']'
    gl = 'none' if g is None else 'some [%s]' % ', '.join(str(int(a[1:])) for a in g)
    lines.append('#guard graggleFlatten %s == %s' % (lst, gl))
    lines.append('#guard (specResults %s).length == %d' % (lst, len(r)))
    if len(r) == 1:
        (only,) = r
        lines.append('#guard specResults %s == [[%s]]' % (lst, ', '.join(str(int(a[1:])) for a in only)))
    clean += g is not None; n += 1
lines.append('end Mochi.Lines.DiffTests')
open('../spec/Mochi/Lines/DiffTests.lean', 'w').write('\n'.join(lines) + '\n')
print(n, 'cases,', clean, 'clean')
