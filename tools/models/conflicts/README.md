# Reviewing a stale landing

The unit of work is a landing and its fixed set of unseen writers and paths.
Only a descendant on main that has seen every writer and read every
required file can discharge it. A live file requires its own key. For a
retired file the reviewer can observe a replacement at the last path or
check absence on a flattenable snapshot. Reads belong to that snapshot.
A later replacement should leave a completed review closed.

## State exploration

`Reviews.tla` projects the obligation onto a single stable path. A worker
reads, then publishes with or without causal coverage. Removal, replacement
and worker loss can interleave with publication. `committed` is the history
of causally valid reviews. `evidence` is what the store records.

Run with JRE 17 and TLC 1.7.4 from this directory in a scratch copy.

```sh
curl -fLO https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar
java -Xmx512m -cp tla2tools.jar tlc2.TLC -workers 2 -config Reviews.cfg Reviews
sed 's/Legacy = FALSE/Legacy = TRUE/' Reviews.cfg > old.cfg
java -Xmx512m -cp tla2tools.jar tlc2.TLC -workers 2 -config old.cfg Reviews
```

Two workers, at most one lost, three generations. TLC generated 7,227
states, 1,438 distinct, depth 15. No deadlock. Evidence matches committed
reviews atomically. A closed review has a commit and stays closed. Every
open obligation can make progress. Eventual permanent closure assumes a
survivor, weakly fair reads and strongly fair causally valid publications.
Legacy mode violates durability after deletion. Even without deletion,
replace, read, replace, publish loses the review.

## Lean refinement

`Review.lean` uses Veil's relational transition system and
`invariant_of_inductive` on Mochi's actual `resolvedBy`. The initial
state contains a covering review. The step relation preserves landed
changes, ancestry, known paths and retirement of witness keys.
`flagReads_cover` ties a named landing's flag reads to snapshot reads
for every stale key with a known path on a consistent base.
`reviewed_closes` supplies the base case for arbitrary witness sets.
`resolution_persists` handles history extensions and stuttering.
This is a conditional safety proof. It does not establish fairness,
preservation through arbitrary renames, or resolution of tree conflicts.

Build Mochi first. Run from the repository root with its Lean toolchain.
The scratch package imports only Veil's core. No solver is needed.

```sh
root=$PWD
scratch=$(mktemp -d)
cp spec/lean-toolchain "$scratch/"
cd "$scratch"
curl -fsSL https://codeload.github.com/verse-lab/veil/tar.gz/d618dab314bf | tar xz
mkdir veil
ln -s "$PWD/veil-d618dab314bf/Veil" veil/Veil
printf '%s\n' 'name = "veil"' '[[lean_lib]]' 'name = "Veil"' >veil/lakefile.toml
printf '%s\n' 'name = "ConflictProof"' '[[require]]' 'name = "veil"' 'path = "veil"' >lakefile.toml
lake build Veil.Core.Tools.Synthesizer.Soundness
LEAN_PATH="$PWD/veil/.lake/build/lib/lean:$root/spec/.lake/build/lib/lean" \
  lean "$root/tools/models/conflicts/Review.lean"
```

The journal-level test is `tools/fuzz/regress/conflicts_review.sh`.
It exercises both kinds of retirement and verifies the original receipt
after another replacement.

