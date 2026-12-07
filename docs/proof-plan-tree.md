# Proof plan: trees (Track 2)

Same rules as `proof-plan-lines.md`. Code in `spec/Mochi/Tree/`, tools in `tools/tree_*.py`.

**Status (2026-11-15): proved.** `Mochi.Tree.tree_iff_spec` (`Main.lean`), from the helpers in `Proof.lean`. Axioms: `propext`, `Classical.choice`, `Quot.sound`, the same as `graggle_iff_spec`. The proof uses only the order facts of `Hist`: unique ids, and `past` transitive, irreflexive and pointing backwards. It doesn't use `ValidOn` or the authors' views, matching `tools/tree_wild.py`.

**Decisions (lead, 2026-12-03):** naming a new inode by the id of its `mk` (as Lines names lines) is accepted, and so are the three departures from Pijul below.

## Operations

- `mk p n k`: makes inode `o.id`, a file or directory, called `n` in `p`. As in Lines, an inode is named by the id of the op that made it.
- `mv f p n`: moves `f` to `n` in `p`. The old location it acts on is the one its `past` saw.
- `rm f`: removes `f`. A directory must be empty in the author's view.

## Spec (`Basic.lean`)

The state maps an inode to (place, alive), with tombstones:

- `mk` and `mv` put the inode at their place, alive;
- `rm` makes it a tombstone at its last place.

Steps never fail and never check the tree. `SpecDenotes ops t` holds iff:

- every hb-respecting schedule gives the same live tree `t`;
- `t` is a tree: every live entry is `Rooted` (it reaches the root through live entries), and no directory has two live entries of the same name.

The plan's four clauses are all here:

- the first is determinacy;
- deletion conflicts are orphans, so not `Rooted`;
- name conflicts are the uniqueness clause;
- cycles are not `Rooted` either.

A removal racing a move (git's rename/delete) is nondeterminism: whichever runs last wins.

## Representation (`Graph.lean`)

Every op on `f` leaves a candidate: `mk`/`mv` an edge to its place, `rm` a tombstone. A candidate is dead iff a later op on `f` saw it.

`TreeDenotes` checks Pijul's conflict classes over the alive candidates:

- zombie file (tombstone plus edge);
- parallel renames (edges to two places);
- zombie directory (edge into a directory with no alive edge);
- duplicate names;
- cycles (`Reach ops f f`).

## Theorem (`Main.lean`)

`tree_iff_spec (h : Hist ops) (t) : TreeDenotes ops t ↔ SpecDenotes ops t`.

## Evidence

- `tools/tree_check.py`: 17,000 forked valid histories, 0 mismatches.
- `tools/tree_wild.py`: 18,000 histories that ignore `ValidOn`, 0 mismatches. The theorem should need only that hb is a strict order and ids are unique.
- `tools/tree_gen_lean.py` regenerates `DiffTests.lean`: 150 cases where Lean's executable spec and flattening match Python.
- `Tests.lean`: one named case per conflict class.

## Where Pijul's choices and the spec disagree

- **Identical concurrent renames.** Two authors move `f` to the same place. The spec says clean: both orders agree. A Pijul-style graph that counts alive name edges, not their targets, reports a multiple-names conflict (`tree_check.py --nodedup`: 26 of 1,500 histories). Our representation dedups targets.
- **rm as a tombstone candidate.** Pijul's `rm` only kills the name edges it saw; the deletion conflict with a concurrent move shows up through the file's dead contents. With no contents here, `rm` leaves a tombstone candidate instead. On valid histories the two agree (`--pijulrm`: 0 mismatches), because nothing acts on an inode after its removal.
- **Refusing steps is not a principled spec.** A sequential semantics whose steps refuse to break the tree drops schedules instead of reporting them. It then calls some conflicted histories clean (`--refuse`: 26 of 1,500). For example, `rm f` racing `mv f` onto a name another author takes: only one order runs. Hence steps that never fail, with tree-ness checked at the end.

## Proof (as done)

1. **Last writer.** The live view of a schedule at `f` is the effect of the last op on `f` in it.
2. **The last op is maximal.** In an hb-respecting schedule, the last op on `f` is not seen by any op on `f`, so its candidate is alive.
3. **Any maximal op can be last.** For an alive candidate `m`, put the ops not above `m` first, then those above `m`. This respects hb by transitivity of `past`, and `m` is the only op on `f` above itself.
4. Hence `Exec` is unique iff the alive targets of each inode agree, and then `t f` is that target.
5. **Rooted iff no zombie directory and no cycle.** The live inodes are finite. A non-rooted live inode has a non-rooted live parent, so following parents must revisit an inode. The proof is by induction on a list of candidates, erasing the current inode.
