#!/bin/sh
# Brute-force evidence for C14 P4 (proof-irrelevant merge): K agents race to
# prove overlapping subsets of N `sorry` theorems, each from the same base, and
# land in a random order. Afterwards main must have no conflict, every theorem
# an agent proved must hold the proof of the first agent that landed one, and
# untouched theorems keep `sorry`. In a second file (A.lean) some of the agents
# each add the same new theorem at the same place, with proofs of their own: it
# must be there once, with the first lander's proof.
# Usage: tools/p4_race_check.sh [rounds] [seed]   (after `lake build mochi`)
set -e
M=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin/mochi
ROUNDS=${1:-20}; SEED=${2:-1}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 - "$M" "$T" "$ROUNDS" "$SEED" <<'EOF'
import os, random, subprocess, sys
M, T, rounds, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
def run(*a, cwd):
    return subprocess.run([M, *a], cwd=cwd, capture_output=True, text=True)
for r in range(rounds):
    d = os.path.join(T, f"r{r}"); os.makedirs(os.path.join(d, "src"))
    N, K = rng.randint(1, 4), rng.randint(2, 6)
    src = "namespace D\n\n" + "".join(f"theorem t{i} : {i} = {i} := by\n  sorry\n\n" for i in range(N)) + "end D\n"
    open(os.path.join(d, "src", "D.lean"), "w").write(src)
    head, tail = "namespace A\n\ntheorem a : True := by\n  trivial\n\n", "theorem b : True := by\n  trivial\n\nend A\n"
    open(os.path.join(d, "src", "A.lean"), "w").write(head + tail)
    run("init", cwd=d)
    # the point of this check is N `sorry` theorems proved in overlapping
    # subsets, so the landings carry sorry text: the local text gate is off
    # for this store (docs/no-sorry-text-gate.md).
    os.makedirs(os.path.join(d, ".mochi"), exist_ok=True)
    open(os.path.join(d, ".mochi", "textgate"), "w").write("gate off\n")
    run("snapshot", "src", cwd=d)
    plans, adders = {}, set()
    for k in range(K):
        run("workspace", "new", f"a{k}", "--base", "1", cwd=d)
        ts = [i for i in range(N) if rng.random() < 0.6] or [rng.randrange(N)]
        plans[k] = ts
        text = src
        for i in ts:
            text = text.replace(f"theorem t{i} : {i} = {i} := by\n  sorry", f"theorem t{i} : {i} = {i} := by\n  exact rfl -- a{k}")
        open(os.path.join(d, "ws", f"a{k}", "D.lean"), "w").write(text)
        if rng.random() < 0.6:
            adders.add(k)
            new = f"theorem new (n : Nat := 0) : n = n := by\n  exact rfl -- a{k}\n\n"
            open(os.path.join(d, "ws", f"a{k}", "A.lean"), "w").write(head + new + tail)
    order = list(range(K)); rng.shuffle(order)
    first = {}
    for k in order:
        p = run("land", f"a{k}", cwd=d)
        assert p.returncode in (0, 3), (r, k, p.stdout, p.stderr)
        for i in plans[k]: first.setdefault(i, k)
    c = run("conflicts", cwd=d)
    assert c.returncode == 0, ("conflict left", r, c.stdout)
    final = run("show", "D.lean", cwd=d).stdout
    for i in range(N):
        want = f"exact rfl -- a{first[i]}" if i in first else "sorry"
        assert f"theorem t{i} : {i} = {i} := by\n  {want}" in final, (r, i, want, final)
    want = next((f"theorem new (n : Nat := 0) : n = n := by\n  exact rfl -- a{k}\n\n" for k in order if k in adders), "")
    final = run("show", "A.lean", cwd=d).stdout
    assert final.rstrip("\n") == (head + want + tail).rstrip("\n"), (r, want, final)
print(f"p4 races: {rounds} rounds, ok")
EOF
