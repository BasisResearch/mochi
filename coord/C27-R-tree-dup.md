# C27-R-tree-dup: resolve 699 and admission of an invalid merged tree

codex-s4p2, 2026-12-13. Lead approved the pre-WAL flattenability guard after Gates repaired main. The guard is implemented in `spec/Mochi/Remote/TreeGate.lean` and wired into both HTTP server modes in `spec/Mochid.lean`; validation and landing evidence follows below. The stronger dirty-base repair rule for705 is now written up in [the separate705 proposal](C27-R-tree-dup-705-proposal.md), with [component-cost evidence](C27-R-tree-dup-705-proposal-evidence.json). It requires lead review; no stronger gate is implemented or landed.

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

The three tree items captured during the incident had the same removed-parent explanation:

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
in a live file. Gates subsequently verified the repair and restored dropped edits; the lead
lifted the freeze. This worker sent no land or resolve during the freeze.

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

## Approved fix: explicit server admission policy

Apply the following rule to the **actual merged main tree before the candidate** and the **merged main tree after its entire planned batch**:

```
allow := !flatten(before).isSome || flatten(after).isSome
```

If main flattened and the candidate makes flatten fail, return a refusal with **no batch, no server actions and no client workspace writes**. Refuse the entire batch before WAL begin; do not persist even its submit record. Keep the existing planner, snapshot, landing, tree and spec definitions unchanged.

The approved pure planner wrapper: compute the existing Plan; for a batch replay its objects/records incrementally with `FState.extend` on the supplied snapshot, then apply the tree rule. A batchless plan returns unchanged. Apply the wrapper to land and resolve requests in both HTTP server modes, as authorized by the lead. Other commands retain their existing behavior. Do not check only the candidate's own snapshot: 699's own snapshot passed.

Compute this inside the planner child. Existing publication-generation validation must cover the checked candidate, and stale candidates must be replanned through the same wrapper. Thus the serial commit uses a policy decision about its actual current snapshot. Do not put a long history replay or a new global lock in the commit lane.

A first implementation can replay the small batch generically. A subsequent proved optimization can reuse the post-state already held by the landing planner. The production-copy trace measured twenty before checks in 1,436 ms and twenty after checks in 1,547 ms (about 149 ms combined per pair). One incremental replay of 699's batch plus its after check took 284 ms. Expect roughly **0.36 s** extra for the generic wrapper on this copy, or about **0.15 s** if the post-state is reused. These were initial shared-host component estimates; the final compiled guard measurement is recorded below. No full store load is required per check.

Acceptance changes deliberately:

- Valid tree -> valid tree: same complete Plan, including bytes, events, replies and workspace actions.
- Valid tree -> invalid tree: refused before any effect. This includes concurrent creation or rename collisions that are currently accepted with flags.
- Invalid tree -> valid tree: allowed, so current tree conflicts can be repaired.
- Invalid tree -> invalid tree: unchanged by this narrowly scoped monotone rule; it does not certify already broken trees.
- Line conflicts with a valid tree, disjoint concurrent additions, reads and batchless retries: remain allowed.

A client-only precheck is weaker because old clients remain able to trigger this behavior. The client should show the stale base and conflicting new paths in the refusal and direct the worker to a fresh main workspace. Do not silently add unseen changes to dependencies, switch the ancestor under the snapshot, or rewrite metadata: those affect provenance, stale flags, and retry recognition.

## Policy proof and earlier review prototype

The new policy cannot equal the old planner on **all** inputs: it is intended to reject 699, which the old planner accepts. Do not claim global old-planner equivalence. Existing theorem statements and spec definitions stay unchanged; the lead explicitly approved this acceptance change before integration.

An unintegrated diagnostic `TreeAdmissionDesign` prototype kernel-checks seven lemmas:

- `allows_iff`: exactly the old-valid-implies-new-valid policy.
- `check_eq_old`: exact entire Plan equality when the policy permits it.
- `check_rejects`: the new refusal exactly when a valid tree would become invalid.
- `rejected_has_no_effects`: no batch and no server actions on rejection; `check_rejects` also fixes the reply as a failure with no workspace actions.
- `accepted_preserves_tree`: admission preserves flattenability from a valid main.
- `broken_base_permitted`: repair paths are not blocked merely because main is already broken.
- `identical_tree_permitted`: unchanged tree results pass.

Nine reduction checks cover clean own snapshots whose union conflicts, disjoint additions, repair, unchanged valid trees and unchanged broken trees. The seven lemmas use only `propext`; `no_sorry_text` reports 0. The implementation below connects before/after to `FState.head` and `FState.extend`, proves full permitted-input Plan equality and pre-WAL rejection, and retains generation revalidation. Its production-copy replay and integration gates are recorded separately from this earlier prototype.

## Implementation and validation

The production wrapper `TreeGate.guard` incrementally extends the same
`FState` held by the supplied snapshot with the complete planned batch. Its
before/after predicates use the actual merged `headView` and `TreeK.flatten`.
`guardB` avoids converting workspace byte arrays to lists merely to identify
the command. The `serve` planner family is wrapped once at construction, so
forked planning, in-process fallback and stale-generation re-planning use the
same policy. The one-shot server wraps its existing `planR` before the proved
process machine receives the plan. No pool sizing, FIFO, admission limits,
snapshot definition, existing theorem statement or spec definition is edited.

Refusal names every implicated inode and its last known path, with the
before-tree path as a fallback, requests **Refresh**, and says nothing was
changed. A replay failure also fails closed. Already invalid actual main is
permitted by the narrow policy; this does not certify a dirty-base repair.

Nineteen kernel-checked lemmas include:

- `allows_iff`, `check_eq_old`, `guard_eq_old`: the precise policy and full old
  Plan equality on admitted inputs.
- `guard_rejects`, `rejected_has_no_effects`: the entire candidate batch is
  removed; no submit record, event or workspace action survives.
- `accepted_preserves_tree`, `after_state`, `guardB_preserves_tree`: an
  accepted batch from a flattenable main publishes a flattenable result using
  the daemon's exact `SnapT.after` transition.
- `rejected_wait`: a batchless refusal takes the reply branch before WAL recv
  or begin. Existing parallel-plan generation validation is retained.
- `clashes_nonempty`: an invalid post-tree has implicated inodes to report.

`guardLazy_eq` proves that the legacy wrapper may defer its store load until
a selected command has a batch, preserving the exact guard value. Reads,
batchless retries and old refusals avoid that extra load.

The remaining lemmas cover unselected commands, no-batch plans, the original
broken-main policy, and equivalence of array/request command classification.
Only `propext`, `Classical.choice` and `Quot.sound` are used. No new assumptions
are added. The old remote/local equivalence theorems remain exactly as stated
for the old planners; the new intentionally restrictive wrapper claims exact
equality only on admitted inputs.

## Final validation on fresh head 729

The approved nineteen-lemma implementation is integrated on acknowledged
workspace `s4-tree-guard-727`, base729. All554 pre-existing `spec/Mochi`
modules are byte-identical to that checkout. The only shared shell edits are
the new import and wrappers at legacy one-shot planning and the central
serve planner construction. This preserves726's refresh/journal fixes and
728's proved path caches. Pool sizing, admission and serial commit are unchanged.

Selected batched requests fail closed when current state is unavailable
(`missing_state_has_no_effects`). P0 owner codex-s4p3 must retain actual state
for mutations or supply a proved mapped-tree admission adapter; an absent
`S.st` must not bypass this policy. No-batch plans and reads retain their values.

| Gate or replay | Final result |
| --- | --- |
| `nice lake build mochi mochid mogi leanfacts`; default build | PASS,869 and502 jobs |
| Existing theorem statements / Spec definitions | 7,066 /173 unchanged; meaning_exact=true |
| Guard axioms | All19 lemmas use only propext, Classical.choice, Quot.sound; no new assumptions |
| no_sorry_text / TCB | 0;74 entries/91 files clean |
| Workflow, typed field land, typed board land | PASS |
| Remote daemon and one-shot | Each42commands, exact stores/events/workspaces/output |
| Typed resolve; limits | PASS |
| Daemon default60-edit crash | PASS,63attempts,4randomkills,6quiet cache/restart checks |
| One-shot default60-edit crash | PASS,129attempts,69kills,5idempotent retries |
| Both-mode small guard HTTP |16commands, land and resolve refused without effects; normal resolve passes; mismatches0 |
| Exact persisted699 native replay | Refused all15paths/30inodes; no batch/events/workspace actions; mismatches0 |
| Fresh-main production-copy HTTP landing | Clean flags; objects/log/base advance; all4checks/mismatches0 |

Exact699 admission took **501ms**, including path diagnostics. Fixture
preparation plus replay took26.23s wall/24.30s user CPU, peak1,977,496KiB
(**1.89GiB**, GNU time). The unchanged private source contains original699;
only a new private output is written. Its before-main is flattenable, its
candidate own tree is valid, and its old merged result is unflattenable.

The final binary's normal pre699 production-copy HTTP run booted in25.602s;
landing took8.302s server/10.392s client. Linux wait4 reports largest-process
peak4,034,756KiB (**3.85GiB**). The all-thread descendant sampler recorded
4,205,965,312bytes summed RSS; shared pages count separately in each process.
These are absolute shared-host figures, not a guard speedup claim. The change
from the preceding111s normal run comes from728's path caches, retained here.

An additional full workspace HTTP699 replay on the initial guard passed all
14checks: both resolve and land refused all15paths without any object/log/WAL/
event/workspace changes, then a normal landing passed. Resolve took551.047s
server and land581.204s, dominated by the old planner and cold flags work.
The final guard has the same loaded-valid-state policy; it was rechecked via
the exact699 native batch, both HTTP transports, full-copy normal landing,
and every integration suite above. The initial optional non-hot replay hit
existing resource caps and is not counted as a guard success.

## Publication, assumptions and handoff

Claim723 landed on an already conflicted board; its two-space format also
failed the typed parser.726 repaired the board under a new inode and dropped
our row. We did not resolve from that old base. The final workspace was
created from actual head729; only our done row and the new boot-regression
claim were appended, preserving all208 other task blocks byte-for-byte.
Lean's actual `readBoard` accepts the210-task result. This landing clears only
our droppedF1139673 andL723; other owners' flags are left to them.

The shell still relies on its existing trusted I/O and generation-validation
wiring. The policy's valid-before and replay premises are runtime checks,
not extra axioms. It intentionally leaves an already-invalid main unchanged
by this narrow rule. The stronger705 dirty-base/frontier rule is a separate,
unimplemented proposal for lead review; it is not included in this landing.

Final Linux deployment binary (lead deploys):
`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-tree-dup/mochid.tree-guard`

SHA256: `a3df0adcdcd2b0ebcbc8a0ee6b43cea7ff04f6fff29693a190f45b7332f5adcf`.

It is byte-identical to `ws/s4-tree-guard-727/spec/.lake/build/bin/mochid`.
Portable diagnostics are in `tools/diag/c27-tree-dup`; private raw-copy logs
and JSON results are under `.worker/c27-tree-dup` (`guard729-*` and
`guard-727-*`). No production file, service or process changes are performed.
The next task is C27-R-boot727: diagnose704→727 boot/RSS growth on a copy.


## Approved705 dirty-base repair follow-up

The lead approved775. The stronger whole-context plus flattenable-result rule, its proof boundary, repeated-refusal diagnostic, exact705/current-head repair tests and gates are recorded in [the implementation report](C27-R-tree-dup-705-implementation.md) and its evidence JSON. Deployed732 remains the clean-base policy; no old statements or Spec definitions change.
