# C27-R-tree-dup: resolve 699 and admission of an invalid merged tree

codex-s4p2, 2026-12-13. Investigation and proposed policy; **no server gate is integrated or landed**. Lead must receive the acceptance change before a gate landing. Gates/P7 own reconciliation of the existing duplicates from current head.

## Finding

The 699 operation is a correct snapshot of a file set against the wrong ancestor for those copied files. The client submits file bytes plus `.mochi/base`; file identity comes from that base, not from equality to the current main's bytes. It is possible to make no further edits to files copied from current main and still request fifteen file creations relative to an older numbered base.

Native replay of a read-only production clone through 702 confirms:

| Snapshot | Files | Tree flattens |
| --- | ---: | --- |
| Change 694's own snapshot | 1,332 | yes |
| Main immediately before 699 (head 698) | 1,358 | yes |
| Change 699's own snapshot | 1,347 | yes |
| Main after landing 699 | unavailable | no |

The actual compact dependencies are 694 -> 689 and 699 -> 694. The forge folds empty merge-heads changes out of displayed dependencies (`Forge/Fold.lean`), so its displayed 694 dependencies are 687/688. Use the compact object for the workspace-base trace.

All fifteen paths below are absent from 694's own snapshot, present in 699's, and already occupied on main immediately before 699. Their contents in 699 and the existing main files are **exactly equal**. The twelve other file writes also show that the intent string “no source edits” is not a statement about the snapshot delta.

The probe reconstructed 699 using `pre.changeView 694`, the checkout of 699's own snapshot, the original read order, metadata and next id 798554. **The complete `cobjC.enc` encoding equals the persisted object 699 byte for byte**, including all ids, edits, texts, reads and dependencies. This rules out a special corrupt tree-op generator: the normal snapshot algorithm produces the recorded object from this base/file pairing.

| Path | Existing inode on main | New inode in 699 |
| --- | ---: | ---: |
| tools/remote/capacity_test.py | 794696 | 798554 |
| machine/kraken/MochiMmap/ClassLoad.lean | 795003 | 798722 |
| machine/kraken/MochiMmap/ConstructorFrames.lean | 795231 | 798950 |
| machine/kraken/MochiMmap/ConstructorStore.lean | 795279 | 798998 |
| machine/kraken/MochiMmap/ConstructorStoreBridge.lean | 795468 | 799187 |
| machine/kraken/MochiMmap/ExternalLegacyWrap.lean | 795636 | 799355 |
| machine/kraken/MochiMmap/ExternalObject.lean | 795881 | 799600 |
| machine/kraken/MochiMmap/ExternalVexWrap.lean | 796006 | 799725 |
| machine/kraken/MochiMmap/HeartbeatCall.lean | 796204 | 799923 |
| machine/kraken/MochiMmap/IOErrorFinish.lean | 796253 | 799972 |
| machine/kraken/MochiMmap/IOFinish.lean | 796327 | 800046 |
| machine/kraken/MochiMmap/ObjectAllocCode.lean | 796448 | 800167 |
| machine/kraken/MochiMmap/PairWords.lean | 796696 | 800415 |
| tools/site/mochid/memory-max.sh | 794864 | 800491 |
| tools/site/mochid/memory_test.sh | 794885 | 800512 |

P7's exact command transcript is now provided in `.worker/c27-tree-dup/p7-report-699.md`. It confirms an actual earlier refresh 682 -> 689, then a resolve of L682 landing 694. A separate head workspace at 693 supplied 27 `shutil.copy2` file copies to the original workspace: fifteen paths absent in the destination and twelve replacements. A separate board rewrite made 28 filesystem writes in total. The script explicitly asserted destination base 694 and source base 693, excluded `.mochi`, and left the destination base unchanged. P7 then resolved L694 without refresh. The first request returned 502; the retry used a different intent and produced 699, exit 5. No metadata editing, rename command, or partially applied refresh is needed or asserted. This agrees exactly with the native reconstruction.


## Client scan versus server snapshot

The client scan did not create or rename Mochi inodes. `Main.lean:587`, `walkB`,
uses OS metadata only to distinguish directories and files, then sends a list
of relative paths and bytes. `agentInputB` separately sends `.mochi/base`.
There is no filesystem-inode identity or copy/rename heuristic in that scan.
The server's pure snapshot function chooses Mochi inode identities.

The phrase “the base already had the path” conflates two different snapshots:

| Copied paths | Source snapshot 693 | Destination base snapshot 694 | Server action in 699 |
| --- | --- | --- | --- |
| 15 additions from 690/692 | present | **absent** | 15 `.mk` operations, with new Mochi inodes |
| 12 existing copied files | present | present | line edits at their existing inode keys; no `.mk` for them |

A higher change number does not imply inclusion of every lower numbered
change. 693 joins 691 and 692; 691 joins 689 and 690. 694 depends only on 689,
so its own snapshot excludes both 690 and 692. Current main already contained
them, which is why merging 699 caused collisions.

For a path that really is present as a clean file in the destination base,
`snapshotB` keeps its Mochi inode and diffs its lines. Replacing the OS file or
its bytes does not change that rule. There are explicit server-side exceptions:
a conflicted line history is removed and recreated under a new inode; a
conflicted base tree is rebuilt by removing its known placements and making
all wanted paths again. Those are intentional resolve behavior, not scan
behavior. The latter is relevant to repair 705, whose base 701 was already
conflicted.

## Source path and why the checks pass

1. `Main.lean` reads the workspace bytes and `.mochi/base` into the request. `Base.change 694` encodes only the numbered ancestor. `workspace new --base head` normally writes a numbered base as well; it is not a durable promise to track future main.
2. `Impl/Agent/Cli.lean:806`, `baseOn`, returns `(some n, true)` for **every numbered base**. Only the separate `Base.head frontier` form checks current frontier equality. Resolve's “main has moved” guard therefore does not reject base 694.
3. `Remote/ResolveC.lean`, `ResolveSelect.run`, passes that base through to `Foot.ResolveThin.checked`. `Fast/SnapshotB.lean`, `doSnapshotB`, uses `changeView 694`; it does not diff against the merged main. `WorkspaceDefs.lean`, `snapshot`, creates every wanted path without a kept base entry through `Build.make` / `.mk`.
4. The checked landing snapshots on 694, then merges the new change into current main. `Fast/Store.lean:458`, `FState.land`, checks that the change exists, has not landed, and its dependencies have landed. It applies the change to main without requiring the resulting tree to flatten.
5. The agent's retry check verifies that the candidate's **own** snapshot matches the submitted workspace. The own snapshot is valid here. This check does not assert that the merge with all current main changes is valid.
6. `undecided` checks conflicts in the workspace's base; base 694 is clean. It cannot detect collisions introduced by merging new inodes with changes outside that base's ancestry.
7. The model intentionally permits conflicted landings, and `landReplyOf` computes and reports their flags and tree conflicts **after** the batch is accepted. The copied replay reports 699 as `stale, conflicted`. An exit of 3 or 5 describes a landed, flagged operation; it is not a precommit rejection.
8. `Forge/Repo.lean:123` implements `files` through `TreeK.flatten`. `Remote/HeadCk.lean:48` converts its `none` to `[]`. That makes a failed enumeration appear as zero files to a head checkpoint. The objects and records remain in history.

Existing correctness statements are consistent with this behavior: snapshots are correct for their own base, merging conserves concurrent operations, and flags identify conflicts. They do not claim that all landed main trees are clean. The serial CLI reproduces the incident without parallel planning.

## Why repair 705 also recreates existing paths

P7's transcript records a real refresh to 701 after 699, then a repair resolve
that landed as 705 before the freeze. Unlike base 694, **base 701's own tree
was already conflicted**. `snapshotB` therefore takes the explicit whole-tree
rebuild branch: `live = []`, remove every known placed inode, and make every
wanted file/directory anew. Copying bytes onto an existing path can consequently
produce a new Mochi inode in this case even if its contents are unchanged.
That decision is made by the server snapshot algorithm.

Read-only decoding of the captured production objects, using the existing
proved `cobjB` decoder, confirms these raw deltas:

| Change | Actual dependencies | `.mk` | `.rm` | `.mv` |
| --- | --- | ---: | ---: | ---: |
| 694 | 689 | 0 | 0 | 0 |
| 699 | 694 | 15 | 0 | 0 |
| 701 | 698, 699, 700 | 0 | 0 | 0 |
| 702 | 681 | 1 | 0 | 0 |
| 705 | 701 | **1,462** | **1,477** | 0 |

705 has 330,062 line ops on 1,360 file keys. Its ancestry includes 690/692/697
but excludes 702 and 703. 702 creates `DroppedW.lean` inode **801705** beneath
parent directory **487955**. 705 removes parent 487955, does not remove unseen
inode 801705, and creates no replacement named `DroppedW.lean`. This leaves
801705 as an orphan under a removed directory, explaining that remaining tree
conflict; it is not another pair from the original fifteen duplicate locations.

The current three tree items have the same removed-parent explanation:

| Child | Created by | Old parent removed by 705 | Child removed by 705 |
| --- | ---: | ---: | --- |
| F801705 DroppedW.lean | 702 | 487955 | no |
| F1135024 C27-S4-P1b.md | 707 | 450736 | no |
| F1135111 HeadCompact.lean | 707 | 487949 | no |

707 depends on 703, not on the repair's replacement directory identities.
None of these three names is made by 705. These are orphaned children, not
remaining pairs from the original fifteen duplicate placements. The raw
object-only diagnostic establishes the edges/removals without loading the
full line environment.

The reported dropped edits follow the same identity replacement:

| Old file inode removed by 705 | Path | Unseen writer |
| ---: | --- | --- |
| 467433 | spec/MmapCheck.lean | 702 |
| 568086 | spec/Mochi/Hot/ItemsC.lean | 702 |
| 778955 | coord/tasks.json | 703 |

The line ops of the unseen writer remain in history on their old inode. The
repair's replacement file uses a new inode, so those old edits no longer appear
in a live file. The freeze and a fresh complete head are necessary for the
current reconciliation. No repair or landing was attempted by this worker
after receiving the freeze context.

The narrow admission policy below prevents the first valid -> invalid event
699. It **would not reject 705** while current main was already invalid. It
must not be described as protection for partial repairs of an already broken
head. Requiring every tree-changing repair's result to flatten would be a
stronger acceptance rule needing its own explicit review.

## Minimal reproducer and controls

Run `python3 tools/diag/c27-tree-dup/repro.py /tmp/NEW-DIRECTORY --mochi /absolute/path/to/mochi`. It refuses an existing output directory, starts no service, clears the remote environment setting, and uses three private local stores.

Each case lands concurrent files on one branch and a stale reader on another. The old workspace then has numbered base 3. Results from the installed CLI:

| Resolve input | Exit | Tree conflict inodes | Main tree |
| --- | ---: | ---: | --- |
| Copy main's 15 added files into the old workspace, then no more file edits | 5 | 30 | broken |
| Leave the old workspace's files unchanged | 5 | 0 | valid, original stale flag remains open |
| Resolve the same flag in a fresh head workspace | 0 | 0 | valid, flag closed |

All controls report `mismatches 0`. The dangerous case's pre-resolve status already says 15 added files relative to base 3. “No edits after copying current files” is insufficient to imply an empty change.

The 502 and changed-intent retry did not generate the `.mk` decisions: the same base/file pairing reproduces the object without HTTP. Changing the intent affects retry recognition, but is not needed to explain the fifteen creations.

## Recommended fix: explicit server admission policy

Apply the following rule to the **actual merged main tree before the candidate** and the **merged main tree after its entire planned batch**:

```
allow := !flatten(before).isSome || flatten(after).isSome
```

If main flattened and the candidate makes flatten fail, return a refusal with **no batch, no server actions and no client workspace writes**. Refuse the entire batch before WAL begin; do not persist even its submit record. Keep the existing planner, snapshot, landing, tree and spec definitions unchanged.

Use a new pure planner wrapper: compute the existing Plan; for a batch replay its objects/records incrementally with `FState.extend` on the supplied snapshot, then apply the tree rule. A batchless plan returns unchanged. Apply the wrapper to all head-changing daemon batches, not just a client's resolve path. Do not check only the candidate's own snapshot: 699's own snapshot passed.

Compute this inside the planner child. Existing publication-generation validation must cover the checked candidate, and stale candidates must be replanned through the same wrapper. Thus the serial commit uses a policy decision about its actual current snapshot. Do not put a long history replay or a new global lock in the commit lane.

A first implementation can replay the small batch generically. A subsequent proved optimization can reuse the post-state already held by the landing planner. The production-copy trace measured twenty before checks in 1,436 ms and twenty after checks in 1,547 ms (about 149 ms combined per pair). One incremental replay of 699's batch plus its after check took 284 ms. Expect roughly **0.36 s** extra for the generic wrapper on this copy, or about **0.15 s** if the post-state is reused. These are shared-host component measurements, not an integrated gate benchmark; measure the integrated wrapper before deployment. No full store load is required per check.

Acceptance changes deliberately:

- Valid tree -> valid tree: same complete Plan, including bytes, events, replies and workspace actions.
- Valid tree -> invalid tree: refused before any effect. This includes concurrent creation or rename collisions that are currently accepted with flags.
- Invalid tree -> valid tree: allowed, so current tree conflicts can be repaired.
- Invalid tree -> invalid tree: unchanged by this narrowly scoped monotone rule; it does not certify already broken trees.
- Line conflicts with a valid tree, disjoint concurrent additions, reads and batchless retries: remain allowed.

A client-only precheck is weaker because old clients remain able to trigger this behavior. The client should show the stale base and conflicting new paths in the refusal and direct the worker to a fresh main workspace. Do not silently add unseen changes to dependencies, switch the ancestor under the snapshot, or rewrite metadata: those affect provenance, stale flags, and retry recognition.

## Proof obligations and review-only prototype

The new policy cannot equal the old planner on **all** inputs: it is intended to reject 699, which the old planner accepts. Do not claim global old-planner equivalence. Existing theorem statements and spec definitions stay unchanged; the policy change needs the lead's explicit review.

An unintegrated diagnostic `TreeAdmissionDesign` prototype kernel-checks seven lemmas:

- `allows_iff`: exactly the old-valid-implies-new-valid policy.
- `check_eq_old`: exact entire Plan equality when the policy permits it.
- `check_rejects`: the new refusal exactly when a valid tree would become invalid.
- `rejected_has_no_effects`: no batch and no server actions on rejection; `check_rejects` also fixes the reply as a failure with no workspace actions.
- `accepted_preserves_tree`: admission preserves flattenability from a valid main.
- `broken_base_permitted`: repair paths are not blocked merely because main is already broken.
- `identical_tree_permitted`: unchanged tree results pass.

Nine reduction checks cover clean own snapshots whose union conflicts, disjoint additions, repair, unchanged valid trees and unchanged broken trees. The seven lemmas use only `propext`; `no_sorry_text` reports 0. Before landing an implementation, connect its before/after values to `FState.head` and `FState.extend`, prove its full permitted-input Plan equality, prove rejection happens before WAL begin, and retain generation revalidation. Then run the complete daemon/remote/limits gates and compare a production-copy replay. None of that integration is claimed done here.

## Coordination and publication

C27-R-tree-dup is active as codex-s4p2 in workspace `s4-tree-dup`, created from head 706. The board entry includes the P7 command-sequence request and the decision to report any acceptance-changing gate before landing. Its board-only landing was refused because base 706 has the unrelated conflict `F801705 spec/Mochi/Hot/DroppedW.lean`. No attempt was made to settle another worker's file. The prepared update must be ported onto a fresh usable head and published when that conflict is closed. A later board read returned 503; no retry loop was started. The subsequent one-off conflicts query still lists tree items F801705, F1135024 and F1135111. No land/resolve is being sent during the freeze; the active task object is also saved separately for the reconciliation owner to include in the repaired board.

Raw input is the unchanged private production copy `.worker/c27-child-start/integrity-store` (objects SHA256 `cfdd591f08f590d14da60bbcfae45f8ec2cd5ebc4d620c8ecbda804480f1b522`, log `9618bb71e69c3d2cc42ecfdb0d76cceaac0292fced1d38df60ef34780d215d51`). Evidence is in `.worker/c27-tree-dup/evidence.json`, `production-trace-exact.log`, `controls/`, `trace/Trace.lean`, and `trace/Policy.lean`. Runtime sources used by the trace are hash-identical to fresh head 706; the only Mochi-module difference between the cached build and 706 is P7b's diagnostic driver. Only normal Mochi reads/workspace/board operations were used; no direct box file, service or process changes and no gate deployment.
