# m1-core: verified store, snapshots over `G`, trees as a kind, and `mochi`

Code in `spec/Mochi/Impl/`, the I/O shell in `spec/Main.lean` (listed in
`TCB.md`), brute-force evidence in `spec/ImplCheck.lean`
(`lake exe impl_check SEED N`). Rules as in `proof-plan-lines.md`.

**Status (2026-11-28): proved.** No `sorry` under `spec/Mochi/Impl/`; axioms
only `propext`, `Classical.choice`, `Quot.sound`. The only unverified code is
the I/O shell in `Main.lean` (`TCB.md`). Next: G2 in practice (below).

## Modules and theorems

| Module | What | Theorems |
| --- | --- | --- |
| `Codec` | Byte codecs with the round-trip law bundled; combinators (prod, sigma, list, option, iso), varints, strings, byte strings. | `dec_enc` (each codec, by construction), `decode_encode`, `enc_inj`. **Proved.** |
| `Hash` | `objHash` = SHA-256 (from `Mochi.Git.Hash.Sha256.Api`); FNV-1a frame checksum. | `objHash_spec` (**proved**: FIPS 180-4). |
| `ObjStore` | `Hash → Bytes` map, generic over the hash. `put` never overwrites and reports collisions. | `get_put`, `put_none_iff`, `get_mono` (immutability), `inv_put`, `get_hash`, `cache_sound` (T7), `getObj_putObj`. |
| `Log` | WAL framing (length, payload, checksum), log records. | `readLog_frames`, `readLog_append` (complete frames survive any trailing bytes), `readLog_torn` (a torn last frame is dropped, nothing else), `readRecords_write`, `readRecords_append`. |
| `TreeKind` | Trees as a Level A `Kind` (predicate candidate graph) with `Merge`. | `render_perm`, `conserve`, `render_append`, `denotes_iff` (↔ `TreeDenotes`), `denotes_iff_spec` (↔ tree spec, via `tree_iff_spec`). |
| `LinesSnap` | Line snapshot = Track 1's `G` + its ops; `step` is total `Incr.apply`. | `inv_*` (`G` = `canon ops` up to order/repetition), `abs_apply`, `abs_join` (the Merge laws), `denotes_iff`, `step_eq_apply`, `build_eq` (= Track 1's `build` on histories). |
| `LinesFlatten` | Verified flattening: checker around a serial-run candidate. | `placeRun_runs`, `placeRun_hist`, `segReach_sound/complete`, `flatten_sound` (no hypotheses), `flatten_complete` (on `Hist`), `flatten_spec` (↔ `SpecDenotes`). |
| `TreeSnap` | Tree snapshot (op list), verified flattening. | `abs_apply`, `abs_join`, `flatten_sound`, `flatten_complete` (↔ `TreeDenotes`, no hypotheses). |
| `Repo` | Registry: tree at `[]`, file inode `f`'s lines at `fileKey f`; `RC` concrete snapshot per key. | `absAt_empty/join/apply`, `fileKey_inj`. |
| `Encode` | Codecs for line/tree ops, dependent edits, changes, change objects. | round trips by construction. |
| `Store` | `EStore`: executable `SnapStore` (finite maps, `RC` snapshots). | `submit_refines`, `land_refines`, `run_refines` (each step is an abstract `SStep`, so a Level B `Step`), `repo_run`, `head_eq_content`, `head_inv`, `head_lines_flatten`, `head_tree_flatten`, `snap_sub_head`, `landC_head`, `land_cost` (G2 inside the store). |
| `Workspace` (+`WorkspaceDefs`) | Checkout and snapshot (tree diff + line diff; Myers O(ND) LCS proposal). | `joinLines_splitLines`, `diffLines_correct`, `snapshot_correct` (all **proved**). |
| `Cli` | The whole `mochi` command as a pure function returning I/O actions. | `doSnapshot_log` (**proved**; about the in-memory `State.log`), `snapshot_lands` (**proved**: from an in-memory `State` whose head view is `View.OK`, `mochi snapshot` either reports a hash collision or lands, and the head then checks out to exactly the workspace. The first statement omitted the collision case and was false: `st.objs` is unconstrained). Checkout after `snapshot --on` + `merge` is brute-force checked only. |
| `CliIO` | The shell's effect on the two files (`Disk.perform`). | `load_init`, `load_snapshot`, `load_merge` (replay gives the computed state), `reach_built` (files made by `mochi` load to a `Built` store), `show_file` (all **proved**). |
| `CliInv` | Stores built by `mochi` commands (`Built`). | `built_run` (**proved**), `wfB_sound` (**proved**), `built_ok`, `built_change_ok`, `built_snapshot` (all **proved**: on any store built by `mochi`, a snapshot reports a collision or lands and checks out to exactly the workspace). |

## Using `mochi`

Build with `cd spec && lake build mochi`; the binary is `spec/.lake/build/bin/mochi`. It works on the repository in the current directory.

```
mochi init                                  # create .mochi/
mochi snapshot [--agent A] [--intent I] DIR # record DIR as a change and land it on main
mochi snapshot --on N DIR                   # record DIR as a change made on top of change N; submit only
mochi merge N                               # land a submitted change (merging it with main)
mochi log                                   # landed changes, in landing order
mochi show [--at N] [PATH]                  # list files (or print PATH) at main or at change N
mochi recover                               # drop a torn tail from .mochi/objects or .mochi/log
```

`show` marks conflicted files `CONFLICT`; a conflicted tree prints `CONFLICT in the tree`. Snapshotting over a conflict replaces the conflicted file (or the whole tree).

## Decisions to review

- **Snapshots carry their ops.** A line snapshot is `(ops, G)`; the
  abstraction to Level A is `render ops`, and `G` is a cache with the
  invariant `G = canon ops`. `G` alone cannot abstract to the Level A view:
  its kills record a delete's id, but the view's dead flags need the delete's
  `past`. A merged snapshot can need *cross kills* (a delete in one parent
  killing an edge from the other), so `step` on an insert also adds kills by
  deletes already present that saw it. In an hb-respecting order there are
  none and `step` is exactly `Incr.apply` (`step_eq_apply`, `build_eq`).
- **`step` is total.** `Incr.apply` refuses missing anchors; landing must not
  fail (T1), and the Level A view contains every op anyway.
- **`flatten` is a checker.** The candidate order comes from a serial run with
  a fixed placement; soundness does not depend on it. Completeness needs the
  snapshot's ops, in order, to be a well-formed history (the same hypothesis
  as `lines_head`). The ranking check is implied by a successful serial run
  (a planted mutation removing it is not caught); it is kept so that
  soundness does not depend on the run.
- **Gate is trivial in `EStore`.** Gates, flags and undo are m1-land's.
- **File content is keyed by inode** (`fileKey f`), so renames keep history.
  The workspace walk never emits moves yet: a moved file is a remove and a
  make.
- **Conflict resolution by replacement.** Snapshotting over a conflicted file
  removes it and makes it again under a fresh inode (its new line history is
  well-formed); over a conflicted tree, everything is replaced. Resolution
  changes (T5) are future work.
- **Performance is quadratic** (lists, no hashing), and every op's `past`
  is explicit, so a change of `n` lines to one file costs `O(n²)`. The LCS
  proposal is Myers O(ND); the rest still dominates (a one-line edit to a
  6,000-line file takes about 25 s). Fine for
  M1 test repositories; the import goal (M1 §3) will need better.
- **Search for existing components (2026-11-28).** `~/Documents/code` has one
  Lean LEB128 encoder (`VerifiedJS/Wasm/Binary.lean`), `partial` and with no
  decoder or proof, so the codecs here are new. No Lean LCS or FNV was found
  locally; the LCS is an untrusted proposal anyway. SHA-256 is m1-mogi's copy
  of pure-algebra/lean4-hash.
- **The object hash is SHA-256** (`objHash`, m1-mogi's copy of lean4-hash, `objHash_spec`: equal to FIPS 180-4). FNV-1a remains only as the log frame checksum. The store's theorems hold for
  any hash, because collisions are detected, never assumed away.

## Evidence (`ImplCheck.lean`)

Per scenario: log framing and torn tails on random bytes; the object store
with a 7-valued hash (collisions on purpose); 20 random line-op sets (causal
and "wild" pasts, random application orders and join splits) and tree-op sets
(with moves and removes); and an 8-step repository scenario mixing
`mochi snapshot`, `snapshot --on` and `merge` on random workspaces. Checks:
the statements above where executable, `flatten` against `graggleFlatten`
and `treeFlatten` (both checked against the Python specs by `DiffTests`),
against the executable specs (`specResults`, `specDenote`) on small
histories, `head = content` as op sets, `snapshot_lands`, merged changes
checking out to their workspace, `load` replaying the written files, and the
G2 bound. Seeds 1–3 × 200 scenarios: about 240,000 checks each, 0 failures.
Planted mutations (no zombie check, no rootedness check, no zombie-file
check, no duplicate-name check, no chain check, no cross kills) are all
caught.

## G2 in practice (lead, 2026-11-28): done

Target: a one-line edit to a 6,000-line file in under 100 ms, with refinement
proofs. **Met:** the shipped `mochi` now runs the fast layer
(`spec/Mochi/Impl/Fast/`), proved to print exactly what the reference `mochi`
prints (`Fast.twin_outputs`), so every reference theorem (`reach_built`,
`built_snapshot`, `show_file`, ...) covers it.

Measured on an M4 under a load average of 18-21: a one-line edit to a
6,000-line file takes 50-70 ms wall (min 142M cycles), steady over 20 edits;
`merge` and `show` take about 40 ms. Baseline before: 32 s per edit and a
35 MB object file (now 150 KB).

What changed:

1. **Canonical pasts** in the reference: `snapshot` sorts each op's starting
   past (`sortIds`), so it is a function of the change's causal past;
   `diffLines_correct` holds for any base with the view's ids.
2. **Implicit pasts.** A stored op is `(id, raw)`; in memory it records its
   change and position at its key, and `Env.hb` asks the change's persistent
   strict-ancestor set (the reachability index). Change objects are linear in
   the change.
3. **Persistent indexed snapshots** (`FL`): `Std.TreeMap`/`TreeSet` keyed by
   naturals plus reversed lists; a landing shares its parent's snapshot and
   costs `O(Δ log n)`; the head is updated by applying the change's ops
   (`landC_head`), or shared outright in a linear history (`headIs`).
4. **Linear-time flatten and diff** (`FL.flatten`, `diffLinesF`), Myers O(ND)
   for the LCS proposal, and a linear `Codec.bytes` decoder.

Proofs (`Fast/LinesRefine.lean`, `Fast/CliRefine.lean`, helpers in
`Fast/Proof/`): `flatten_eq` (indexed flatten = reference flatten on
canonical snapshots), `abs_apply`/`abs_join`/`canon_*`, `diffLinesF_eq`,
`diffLines_pasts`, `sim_submit`, `sim_land`, `sim_snapshot` (the fast snapshot
change expands to the reference one, by coverage), `sim_checkout_*`,
`twin_outputs`, `twin_reach`. Statement changes found during the proofs, all
by counterexample and called out in their commits: `abs_*`/`canon_*` need a
canonical base snapshot and `Env.WF`; `sim_submit` expands with the
post-submit state and needs its deps submitted; checkout simulation is for the
store's own views; `Twin` names `Cli.run` (a bare `run` had resolved to
`Fast.run`).

Remaining costs: each load replays the log (linear in total change size) and
re-hashes every object; a checkpoint of the head would make load independent
of the history.

**`ByteArray` checkpoint path (2026-12-04, proved).** `Impl/BCodec.lean`:
`BCodec c` ties a `ByteArray` encoder/decoder to a list codec `c`, in both
directions and on every input (`enc_ok`; `dec_ok`/`dec_eq`: the fast decoder at
index `i` returns `c.dec (arr.toList.drop i)` with the rest as an index).
Instances for `nat`, `bool`, `iso`, `prod`, `sigma`, `list`, `option`, `bytes`,
`char`, `string`. `Impl/Fast/CkptB.lean`: instances for every codec `ckptC` is
built from (`ckptB : BCodec ckptC`), `frameB_eq`, `readCkptB_eq` (on every
input), and `runCB_eq`: `runCB`, with the checkpoint read and written as a
`ByteArray`, is `runC` up to `toList`. `mochi` runs `runCB` (since 2026-12-05); `impl_check`
compares the two paths too. On a 6,000-line file with 100 one-line edits
(440 KB checkpoint), instructions retired: `log` 0.78 G to 0.49 G, a one-line
snapshot 1.63 G to 1.35 G (0.99 G to 0.83 G right after a checkpoint). What is
left of the decode is building the checkpoint's `List UInt8` values (texts,
hashes), which `Ckpt`'s types require.

**Load profile and the double decode (2026-12-05, proved).** Without the
objects file `runC` used to decode and rebuild the whole checkpoint and then
ask for the objects whenever records were past it, so the shell rebuilt the
checkpoint twice. `loadC` now reads only the checkpoint's first bytes
(`peekLogLen`: frame length, `version`, `objLen`, `logLen`) and asks for the
objects unless the checkpoint claims the whole log; `loadC_eq` (`loadC` is the
old load, `loadC0`), `peekLogLenB_eq`, `loadCB_eq`; `runC_refines`,
`creach_disk`, `runCB_eq` unchanged. `mochi log` on a 6,000-line file:
401 M to 247 M instructions at 319 changes, 583 M to 347 M at 999 (same output).

Where a load from the checkpoint goes at 999 changes (250 KB checkpoint, about
8,000 line ops; instructions retired, cumulative stages): process start and
read 34 M; decode 92 M; re-submitting the changes 47 M (ancestor sets 8 M);
rebuilding the head's line graph 80 M; texts, `mainSet` and the tree index
49 M; replaying 4 records and `showLog` 29 M. From 71 to 999 changes the load
grew by 115 M, split about evenly between decoding (+30 M), re-submitting
(+29 M), the head rebuild (+24 M) and the texts map (+30 M). Inserting stored
indexes instead of re-submitting (measured by re-inserting a loaded state's
maps) costs 15 M, so storing them would save at most about 27 M of 347 M here:
every remaining cost is linear in the state's size (ops, texts, the head
graph with its tombstones), which only compaction (C11) or loading lazily per
command reduces.

## C11: tombstone compaction behind a horizon (H2 = option 2)

**Status (2026-12-05): spec-level theorems proved.** `compact_denotes_iff`,
`compact_iff_spec`, `compact_still_dead`, `compact_fold_iff`
(`Lines/Proof/Compact.lean`), `gate_refuses_old`, `gate_behind`,
`gate_needed`, and `head_eq_content_compact_built` (`Impl/Proof/Compact.lean`)
are proved; axioms only `propext`, `Classical.choice`, `Quot.sound`.
`HeadEqContentCompact` as first stated is false (`head_eq_content_compact_false`,
proved). Not done: wiring compaction into the fast state (after C12) and a size theorem.

**Fast layer (2026-12-06, before C12).** `Fast/Compact.lean`: `FL.compact`
(pseudo-edges take the last hop's creator and flag, so their `eKey` and dead
flag are the last hop's; merged per (source, target, dead flag) through a hash
set; one pass for the outgoing index of `X`, a memoised search per entered
line of `X`, no scan over all edges per removed line) and `CFL`, a compacted
snapshot that keeps the serial run with `X` spliced out (`FL.compactOrd`),
because `FL.flatten` replays every op to get its candidate order and a kept
insert may be placed after a removed line. Later inserts never name a removed
line, and inserting after `u` commutes with splicing out `x ≠ u`.
`Fast/CompactSpec.lean` states `CompactAgree` (same lines, same edges as
(source, target, dead flag) and as many, same alive and zombie; not literal
equality, the merged representative may differ), `CFLDenotesIff`,
`CFLApplyAgree` (fast counterpart of `compact_fold_iff`), the horizon
`FState.horizon` (`K = 64`), `compactable`, and `HorizonBehind`. Proved
(`Fast/Proof/Compact.lean`): `horizon_behind : HorizonBehind`, `ctx_canonF`
(the canonical fast snapshot of a modelled history meets the fast flatten
proof's hypotheses), `CFL.ofFL_flatten`. Evidence: `Fast/CompactTests.lean`
(`tools/gen_lean_fast_compact.py 300 5`): 1,140 cases (with and without later
ops), fast graph and flatten agree with `G.compact`/`G.applyAll` on every one.
Cost (`lean --run`, interpreted, MBP under load): compacting half of a linear
file's lines is linear, about 50 µs per line (290 ms at 6,000 lines); the
compacted snapshot flattens to the same document.

Proved since (2026-12-06): `FState.Inv.anc_trans` (ancestor sets are
transitive on every store with the bookkeeping invariant, by induction on the
size of the ancestor set) and `horizon_behind_inv` (`horizon_behind` without
the `AncTrans` hypothesis there), `Fast/Proof/CompactStore.lean`; and
`compact_agree : CompactAgree`, `Fast/Proof/CompactAgree.lean`: the canonical
snapshot's edges are the history's reversed under `toE`; `closeX` is
`XTo`-reachability; the memoised search returns the exits of the lines
reachable through `X` (fuel by a potential: work list plus edges leaving unseen
lines of `X`); both merges keep one pseudo-edge per (source, target, dead flag)
of the same candidate set, so the triples and counts agree; alive and zombie
follow from vertices and triples.

Then `cfl_denotes_iff : CFLDenotesIff` (`Fast/Proof/CompactFlat.lean`):
`flattenL g L` is the flatten checks on a graph over a given order, sound for
any order and complete for an order in which every edge goes forward and which
holds every line; the fast checks over an order compute it on any graph that
agrees with the snapshot when the incoming index lists exactly the edges into
each line (`flattenOrd_eqA`); the stored order is the history's serial run
with the removed lines cut out (`compactOrd_list`), and every edge of the
compacted graph joins kept lines that a path of the history's graph joins
(`Sim.sound`), so it goes forward in it. And `cfl_apply_agree : CFLApplyAgree`
(`Fast/Proof/CompactApply.lean`): `GraphAgree` does not carry over a delete
(whether it kills an edge depends on the creator, which a triple forgets), so
the simulation keeps each edge's kill class, the later deletes of its target
that saw its creator (`kap`); a kept edge has the same creator on both sides,
and a pseudo-edge's creator on either side is a last hop out of a removed line,
which every later delete of the target saw (`kap_lastHop`), so the merged
representative does not matter. An insert adds the same two edges on both
sides, a delete maps every edge's (source, target, flag, class) by the same
function, and the stored run stays the full run with the removed lines cut out
(`lstep_filter`). All of the C11 fast-layer statements are now proved; what is
left waits for C12 (compaction inside the store's transitions, checkpoint v3,
`twin_outputs` up to compaction).

Files: `Lines/Compact.lean`, `Lines/Proof/Compact.lean`,
`Lines/CompactTests.lean`, `Impl/Compact.lean`, `Impl/Proof/Compact.lean`,
`tools/compact_check.py`, `tools/gen_lean_compact.py`.

**What is removed.** A line is *dead* when it is inserted and every incoming
edge is killed (`Dead`). `G.compact X g` drops the lines `X`, every edge
touching them, and the kills of those edges. Each path `a → x₁ → … → xₙ → b`
(`a`, `b` kept, every `xᵢ` in `X`) becomes a *pseudo-edge* `a → b` (Pijul's
pseudo-edges). It takes the creator and kills of the last hop `xₙ → b`, so
every kept line's incoming edges keep their dead flags, and aliveness, zombies
and reachability among kept lines do not change. Pseudo-edges with the same
ends and the same dead flag are merged. This is safe because a later delete
of `b` has both possible creators in its past: `b`'s insert, and `xₙ`'s insert
behind the horizon. Without the merge, `n` deleted concurrent lines leave `n`
parallel pseudo-edges.

**Which lines (policy).** Removing every line behind the horizon can make the
head larger. `k` lines inserted just before `x` and `k` just after it,
concurrently, then `x` deleted, contract to `k²` pseudo-edges
(`compact_check.py`, "quadratic"). The policy removes a candidate only if
contracting it adds no edges, and repeats until nothing changes. On the long
histories, one greedy pass kept 23 tombstones of 142 against 1 for the
repeated pass. The theorems hold for any `X` of dead lines behind the horizon,
so the policy is untrusted.

**The horizon in mochi's store.** mochi has no workspace registry. A plain
`snapshot DIR` is based on the current head and lands at once, so a working
directory never holds an old base. The only old bases are explicit:
- open changes: submitted by `snapshot --on N` and not landed;
- future `snapshot --on N`.

The horizon is a landed change `h`: the newest main change that is an
ancestor of, or equal to, the base of every open change, and at least `K`
landed changes behind main's tip. `K` is a retention window; see the open
questions. Compaction may remove a line only if it is dead in the head and
some delete of it is in `h` or an ancestor of `h`. With `H` the ops of `h` and
its ancestors, this is `gate_behind`'s `hX`.

**The gate and the rebase error.** A new change must have `h` among its
dependencies or their ancestors (`horizonGate`).
- `snapshot --on N`, with `N` landed but older than the horizon, is refused
  with `rebaseError N h`: `change N is behind the compaction horizon (change
  h): snapshot on change h or later, then rebase`.
- `merge M` of an open change cannot fail the gate: the horizon never passes an
  open change's base.
- `gate_refuses_old` (proved): the gate refuses exactly such bases.
- `gate_behind` (proved): every op of an accepted change is then behind the
  horizon of every compacted line, because an op's past is its change's
  ancestors' ops (`Env.hb`). So `CompactFoldIff` covers everything that lands
  later.
- `gate_needed` (proved, by `decide`): a concurrent op that fails the gate gets
  stuck on the compacted head and applies on the uncompacted one.
- `compact_check.py` K5: with lines dead but not behind the horizon, 5,745 of
  14,647 sampled continuations get stuck, and 6 more apply but give the wrong
  document.

**Where the compacted state lives.**
- **Log.** The log is never compacted. The reference `Cli.run` and full replay
  are unchanged. `snapshot --on` and `show --at` keep their full-replay path
  (`needsFull`):
  - `show --at N` for `N` older than the horizon still works, at replay cost;
  - `snapshot --on N` for such `N` is refused (above).
- **Head.** Compaction is part of the fast state's transitions. After a land
  that advances the horizon, the head FLs are compacted by a deterministic
  function of the state. So full replay and checkpoint load produce the same
  compacted state, and `runC_refines` keeps its literal-equality relation.
- **Per-change snapshots.** `snaps` stay uncompacted; `headIs` must be cleared
  when the head is compacted, otherwise `landHead` would replace the head by
  an uncompacted snapshot.
- **Proposed checkpoint format, v3 (`Fast/Ckpt.lean` is C4's, not rewritten
  yet).** Bump `ckptVersion` to 3; a v2 checkpoint fails the version check, so
  load replays in full. A compacted head is a `CFL` (`Fast/Compact.lean`): its
  graph is no longer `FL.apply` of an op list, and its order is no longer the
  replay of its ops. `ext` key 1 holds, encoded with the existing codecs:
  - the horizon change id (`nat`);
  - per compacted head path: `verts` (list nat), `edges` (list of
    (aKey src, aKey dst, creator, flag), pseudo-edges included), the dead edge
    keys (list nat), the remaining `dels` (list (nat, list nat)), the kept op
    ids `opsRev`, and the serial run as its list (`FL.ordList`, list nat;
    `FL.ofList` rebuilds it) or none if the run failed.
  `has` and `inc` are rebuilt on load (`inc` from `edges`, `has` from the op
  table, which C4 already re-submits). Uncompacted paths keep the v2 entry
  (op ids, rebuilt by `FL.apply`). Load equals replay only if replay compacts
  at the same points with the same policy, so the policy (repeated pass) must
  be a deterministic function of the state, as decided.
- **Landing on a compacted head** must apply the change's own ops, as
  `headApply` does. A union with the dependencies' snapshots, as
  `EStore.landC` does, would put compacted lines back and miss kills on
  pseudo-edges. `compact_check.py` K2 checks apply, not union.

**Statements** (`Prop` defs; proved as noted in the status):
- `CompactDenotesIff`: compacting dead lines keeps the denotation.
- `CompactIffSpec`: the compacted canonical graph denotes exactly the
  specification (`graggle_iff_spec` restated).
- `CompactFoldIff`: later ops behind the horizon apply to the compacted graph
  one by one, never get stuck, and denote the specification of the whole
  history.
- `CompactStillDead`: lines behind the horizon stay dead.
- `HeadEqContentCompact` (`Impl/Compact.lean`): `head_eq_content` restated for a
  compacted head snapshot of any reachable `EStore`. **False**
  (`head_eq_content_compact_false`): `EStore.submit` accepts any change with a
  fresh id, so one change can carry the non-history ops `cexOps` at a file key;
  the head is then `canon cexOps`, which denotes nothing, while compacting its
  tombstones 10 and 11 denotes `[13]` (`Lines.Incr.compact_needs_hist`).
  Replaced by:
  - `head_eq_content_compact_of_hist`: the same with the head's ops a history;
  - `head_eq_content_compact_built`: for every store `mochi` builds
    (`Cli.Built`), at every line file `fileKey f`, with no extra hypothesis
    (the head's ops are a history there: `BuiltInv.Good.histH`).

**Evidence (2026-12-05).**
- `compact_check.py`, seeds 11–16, 2,000 histories each (12,000 in all):
  - K1 (compacting any subset of dead lines keeps the flattening, against the
    uncompacted graph and the tombstone spec, with and without the merge):
    137,440 cases;
  - K2–K4 (fold later ops over the compacted head; equal to compacting the
    whole history; spec of the whole history; lines stay dead): 30,440 cases,
    12,263 of them with later ops;
  - the policy run: same checks.

  No failures in any of them.
- `CompactTests.lean`: 417 `#guard`s; the Lean `G.compact`/`applyAll` agree
  with the Python model and the tombstone spec.
- Sizes (`compact_check.py SEED 0 --sizes`), long two-editor histories with
  conflicts resolved by deletes, verts+edges:

  | Ops | Live lines | Dead lines | Uncompacted | Policy | Tombstones kept |
  | --- | --- | --- | --- | --- | --- |
  | 100 | 20 | 40 | 180 | 77 | 1 |
  | 200 | 4 | 98 | 306 | 14 | 0 |
  | 300 | 18 | 141 | 477 | 71 | 2 |

  - Seed 7 gave about 3.5 × live with the policy.
  - The wide-component stress is constant (9) for 4 to 32 deleted concurrent
    lines.
  - No size bound is stated yet; see the proof plan.

**Proof plan.**
1. `CompactDenotesIff`/`CompactIffSpec`: contraction preserves aliveness of
   kept lines and reachability among them (path lemmas on `G.Reach`), then
   `denotes_iff`. About 400 lines.
2. `CompactStillDead`: a later op cannot add an edge into `x` (it would have
   to name `x`, which it saw deleted, so `ValidOn` forbids it). Its deletes
   only add kills. About 100 lines.
3. `CompactFoldIff`: invariant `applyAll more (compact X (canon ops)) ≈
   compact X (canon (ops ++ more))` up to pseudo-edge representatives (K2
   checks it as sets of (src, dst, dead)), then 1 on `ops ++ more`. The merge
   needs the creator-interchangeability lemma. About 600 lines.
4. `HeadEqContentCompact`: 1 with `LinesS.denotes_iff` and `head_eq_content`,
   plus `compact` respecting `Same`. About 100 lines.
5. Fast layer: compacted FL, `FL.compact` refining `G.compact`; SRel restated
   up to compaction; the twin proof uses 3. That is m1-mogi's area, so it
   needs coordinating. About 800 lines.
6. A size theorem, if wanted: with the repeated policy, every kept tombstone
   has in·out > in+out after merging. A bound in live lines plus open-change
   context needs a measure of concurrency width. Not attempted.

**Decided by the lead (2026-12-05).**
- Retention window `K = 64` landed changes.
- `snapshot --on N` before the horizon is refused with `rebaseError`; no
  `--rebase`.
- `show --at N` before the horizon keeps working through full replay.
- Replay compacts too, deterministically at each land that advances the
  horizon, so checkpoint load equals replay. `twin_outputs` is restated up to
  compaction by m1-core after m1-mogi's incremental snapshot lands; the
  spec-level theorems come first.
