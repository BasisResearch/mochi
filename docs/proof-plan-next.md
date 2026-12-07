# Proof plan, round 2

Same rules as `proof-plan-lines.md`:

- Brute-force every statement in Python (`tools/`) before proving it.
- No `sorry`, `axiom` or `native_decide`.
- Lean core only.
- Never weaken a statement without telling the lead.
- Commit the statement (with `sorry`) plus its brute-force evidence *first*, so the lead can review it. Then prove it.

## Track 1: incremental graggles (Pijul's "patches commute")

`spec/Mochi/Lines/Incremental.lean`.

**Status: proved** (2026-11-15). `commute`, `adequacy` (exact form `build_eq_canon`), `denotes_iff`, `incremental_iff_spec`, `flatten_build`, `unrecord` and `unapply_last`, with `#print axioms` showing only `propext`, `Quot.sound` and `Classical.choice`. Brute-force evidence: `tools/incr_check.py`, 7,500 histories, about 105,000 hb-respecting orders, 0 failures.

One change from the plan: an edge's dead flag is derived from `kills`, a list of (edge, deleting op) pairs, rather than stored as a bare `Bool`. With a bare flag, unrecord of a delete is not a function of `(G, o)`. Two concurrent deletes of `x` from the same view leave the same flags as one delete does, but unrecording one of them must leave the edge dead, while unrecording a sole delete must revive it (check C5 finds about 700 such cases per 1,500 histories). Pijul does the same thing: it labels a deleted edge by the change that deleted it. `adequacy` still states the flag form, `g.dead e = e.dead ops`.

What it doesn't cover yet: `flatten_build` is stated for the history's own order. For other orders, `incremental_iff_spec` gives the `Denotes` form. The executable `G.flatten` result would also need a uniqueness lemma for `mergeSort` on a strict total order.

**Definitions.**
- An explicit graph state `G`: vertices, edges carrying their creator id and a dead flag.
- `apply : Op → G → Option G`:
  - `ins` needs its anchors as vertices, live or dead, and a fresh id.
  - `del x` needs `x` as a vertex, and marks dead the edges into `x` whose creator is in the delete's `past`.

**Theorems.**
1. **Commutation.** For `Hist ops` and any two hb-respecting orders `l₁` and `l₂` of `ops`, folding `apply` from the empty graph succeeds for both and gives the same `G`, up to permutation of its lists.
2. **Adequacy.** The folded `G` has exactly `edges ops`, with dead flags equal to `Edge.dead ops`. So `alive`, zombies, reachability and `graggleFlatten` computed from `G` agree with the set-defined graggle, and `graggle_iff_spec` transfers to the incremental implementation.
3. **Inverses.** Pijul's `unrecord`: removing a hb-maximal op from `G` is exactly applying the other ops. That is, an inverse exists for maximal ops.

## Track 2: trees (files, directories, renames, moves)

`spec/Mochi/Tree/`. **Done:** `tree_iff_spec` is proved. See `proof-plan-tree.md` for the spec as built and where it departs from Pijul.

**Operations:**
- `mk f parent name kind`
- `mv f newParent newName`, where the author saw `f`'s old location
- `rm f`

Each operation carries `past`, as in Lines.

**Spec, in the Lines style.** The state is a sequential map from inode to (parent, name, alive), with tombstones. A schedule is any hb-respecting order. The result is clean iff all of the following hold:
- every serial explanation gives the same live tree;
- there is no deletion conflict: a concurrent `mk` or `mv` into a removed directory is the analogue of a zombie;
- there is no name conflict: two live entries with the same name in the same directory;
- there is no cycle: a directory concurrently moved inside its own descendant.

**Representation, Pijul style.** Each inode has a set of candidate (parent, name) edges, with dead flags as in graggles. The flattening checks each of Pijul's name-conflict classes: parallel renames, duplicate names, and cycles.

**Theorem.** `tree_iff_spec`, in the same shape as `graggle_iff_spec`. Brute-force the spec and the representation *against each other* until they agree, and only then fix the statement. Report any place where Pijul's choices and a principled spec disagree.

## Track 3: Level D, snapshots and pushouts

`spec/Mochi/Store/`.

**Status (2026-11-15): proved**, no `sorry`, axioms only `propext`, `Quot.sound` and `Classical.choice`. Brute-force evidence: `tools/store_check.py` (seeds 4–7 × 3,000 forked histories, 0 failures; planted mutations are caught).

- `LinesKind.lean`: `linesKind : Kind` over the predicate graggle `render ops` (vertices, edges with creators, delete records; dead flags derived). `denotes_iff` matches it with the list graggle, and `denotes_iff_spec`/`clean_iff_spec` connect `Clean` to `graggle_iff_spec`.
- `Pushout.lean`: `union_isPushout`, `isPushout_unique` (the pushout is the union, on the nose), `inter_isPullback`, `render_append`, `render_inter`, and `graggle_merge_isPushout`: the graggle of merged sub-histories is the pushout over the graggle of the common base, which is the pullback.
- `Snapshot.lean`: a store with per-change snapshots, generic over any kind with a `Merge` (render of a concatenation is the join), with lines as an instance. `step_refines`/`run_refines` (each store step is a Level B step), `head_eq_content` (main's snapshot is `Repo.content` at every path), `snap_eq_past` (each landed change's snapshot is the view of its causal past), `lines_head` (for lines, main's snapshot denotes `d` iff `SpecDenotes` of the landed ops), `land_cost` (G2).

Decisions to review:

- **Morphisms include delete records**, not only "dead flags monotone". Dead flags are derived from the records, so monotonicity follows (`Hom.dead`). With dead-monotone morphisms only, the union is still a pushout but is unique only up to isomorphism, since the records are not determined by the flags.
- **The category is thin** (a morphism is an inclusion proof), so commuting squares and uniqueness of the mediating map are automatic. The content of the universal property is existence of the mediating map, and that every pushout equals the union.
- **Downward closure is not needed** for the pushout statement, so it is not a hypothesis (a strengthening). Unique ids (from `Hist`) are needed only for the base to be the pullback.
- **Cost is stated at list level**: `touched A B C` is the edges written into the first parent's snapshot when landing a change `C` whose other parents bring `B`, and `|touched| ≤ |edges C| + |edges (B \ A)|`, independent of `|A|`. The predicate store has no notion of size, so G2 is not stated inside `SnapStore`; this should move there once the snapshot is Track 1's explicit `G`.
- Still to do: re-express part 3 over Track 1's incremental `G`.

1. **Lines as a Level A `Kind`.** The view is the set-defined graggle, which is order-blind by construction. Prove that `Kind.render_perm` and `conserve` hold, and connect `Clean` to `graggle_iff_spec`.
2. **Pushout.** A category of graggles over named vertices and edges, where a morphism is an inclusion of vertices and edges that preserves dead flags monotonically. The union of the graggles of two sub-histories sharing a common downward-closed base is the pushout: Mimram–Di Giusto's universal property, stated and proved. In addition, `graggle (ops₁ ∪ ops₂)` is that pushout.
3. **Store refinement.** A store keeps a snapshot (a graggle) per landed change. Landing a change merges the snapshots of its parents with the pushout, then applies the change. The theorem is that the snapshot at `main` equals the Level A `Repo.content` of the landed set, at every path, for the lines kind. Cost (G2) is stated as the number of edges touched being at most the size of the change plus the merge size.

Once Track 1 lands its `G`, re-express part 3 over the incremental `G`.

## Track 4: crashes and syscall failures (T10)

`spec/Mochi/Crash/`. **Done for the model protocol:** `t10`, `recover_live` and `serve_live` are proved about `wal`, the protocol in `Wal.lean`. The `mochi` shell does not run it yet, and today's shell violates T10. Recoveries are not yet proved to agree with each other (the gap in `proof-plan-crash.md`). Plan, evidence and the proof are in `proof-plan-crash.md`.

- A Ferrite-style file model (durable bytes, cached bytes, pending operations per file and for the directory) where every system call can fail, `fsync` failure follows Linux (fsyncgate), and a crash is a kill or a power loss.
- Perennial's structure: one boot program, restarted after every crash (`Exec`), and a crash-invariant rule (`crash_adequacy`).
- T10 for the store protocol `wal` over Mochi's two files: every recovery returns what the issued batches allow, with acknowledged batches whole.

