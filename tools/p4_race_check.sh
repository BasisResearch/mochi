#!/bin/sh
# Overlapping proof edits on one base. Only the first may advance main.
# A later edit can add the remaining proofs after observing the winner.
set -eu
R=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
python3 -B - "$R" "$@" <<'PY'
from pathlib import Path
import os, random, subprocess, sys, tempfile
root = Path(sys.argv[1])
sys.path.insert(0, str(root / 'tools'))
from fuzz.checked_genesis import genesis
binary = root / 'spec/.lake/build/bin'
rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 20
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)


def declarations(n, owners):
    def proof(i):
        return 'rfl' if i not in owners else f'exact rfl -- a{owners[i]}'
    return ''.join(f'theorem t{i} : {i} = {i} := by\n  {proof(i)}\n\n' for i in range(n))


def addition(who):
    return '' if who is None else f'theorem fresh (n : Nat) : n = n := by\n  exact rfl -- a{who}\n\n'


def write(d, n, owners, who):
    (d / 'D.lean').write_text(declarations(n, owners))
    (d / 'A.lean').write_text('namespace A\n\n' + addition(who) + 'end A\n')


def race(d):
    def run(*args, expected=0):
        p = subprocess.run([binary / 'mochi', *args], cwd=d, env=env, capture_output=True,
                           text=True, timeout=120)
        assert p.returncode == expected, (args, p.returncode, p.stdout, p.stderr)
        return p.stdout + p.stderr

    def wal():
        return tuple((d / '.mochi' / f).read_bytes() for f in ('objects', 'log'))

    n, k = rng.randint(1, 4), rng.randint(2, 6)
    src = d.parent / 'src'
    src.mkdir()
    write(src, n, {}, None)
    env = {**os.environ, **genesis(binary / 'mochi', binary / 'mochid', d, src)}
    plans, adders = {}, set()
    for a in range(k):
        run('workspace', 'new', f'a{a}', '--base', '1')
        plans[a] = [i for i in range(n) if rng.random() < 0.6] or [rng.randrange(n)]
        if rng.random() < 0.6:
            adders.add(a)
        write(d / 'ws' / f'a{a}', n, dict.fromkeys(plans[a], a), a if a in adders else None)
    order = list(range(k))
    rng.shuffle(order)
    first, new = {}, None
    for rank, a in enumerate(order):
        if rank:
            before = wal()
            msg = run('land', f'a{a}', expected=1)
            assert 'private proposal P-' in msg and before == wal(), msg
            proposal = next(line.split()[2] for line in msg.splitlines() if line.startswith('private proposal P-'))
            for f in ('A.lean', 'D.lean'):
                assert run('proposal', 'file', proposal, f) == (d / 'ws' / f'a{a}' / f).read_text()
        old = first.copy(), new
        for i in plans[a]:
            first.setdefault(i, a)
        if a in adders and new is None:
            new = a
        if not rank:
            run('land', f'a{a}')
        elif old != (first, new):
            name = f'reviewed{a}'
            run('workspace', 'new', name, '--base', 'head')
            write(d / 'ws' / name, n, first, new)
            run('land', name)
        run('conflicts')
        run('workspace', 'new', f'observed{a}', '--base', 'head')
        got = d / 'ws' / f'observed{a}'
        assert (got / 'D.lean').read_text() == declarations(n, first)
        assert (got / 'A.lean').read_text() == 'namespace A\n\n' + addition(new) + 'end A\n'


for _ in range(rounds):
    with tempfile.TemporaryDirectory() as td:
        race(Path(td) / 'store')
print(f'p4 races: {rounds} rounds, ok')
PY
