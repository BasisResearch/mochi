import random, sys, lines_bruteforce as L
from nd_stress import forked_history
import tomb_check as T
# the counterexample
ops = [L.Op(0, ('ins','L0',L.START,L.END), []), L.Op(1, ('ins','L1','L0',L.END), [0]),
       L.Op(2, ('ins','L2','L0','L1'), [0,1]), L.Op(3, ('del','L1'), [0,1,2]),
       L.Op(4, ('ins','L4','L0','L2'), [0,1,2,3]), L.Op(5, ('del','L0'), [0,1]),
       L.Op(6, ('ins','L6','L1',L.END), [0,1,5])]
print('counterexample: tomb=', T.denotes(ops), 'graggle=', L.graggle(ops))
rng = random.Random(int(sys.argv[1])); mism = 0; st = {'clean':0,'conflict':0}
for t in range(int(sys.argv[2])):
    if rng.random() < 0.5:
        ops = forked_history(rng, base=rng.randrange(1, 4), extra=rng.randrange(1, 6))
    else:
        ops = L.random_history(rng, n_agents=3, n_ops=rng.randrange(3, 8))
    s, g = T.denotes(ops), L.graggle(ops)
    st['clean' if s is not None else 'conflict'] += 1
    if s != g:
        mism += 1
        if mism <= 3:
            print('MISMATCH tomb=', s, T.results(ops), 'graggle=', g)
            for o in ops: print('   ', o.id, o.raw, sorted(o.past))
print('seed', sys.argv[1], 'mismatch', mism, st)
