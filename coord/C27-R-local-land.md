# Local land on a production-sized clone

Owner: codex-s4p2. Initial integration base:1577; final publication base:1613. No production write or box change.

Current result: **49.07s, 4.36GiB peak RSS**, fresh footprint and no daemon;
canonical bytes, reply and2423 files match the loaded oracle with0 mismatches.
The implementation landed1588 and P0 closed its flags in1610. The final
publication retains that repair and adds the remaining client wiring/tests.
Current-head mandatory gate: **10 passed, 1 documented expected (text-gate
scope), 0 unexpected**. Its production-hot Cove4GiB case actually passes.
The earlier9/2/0 counts below are historical for the old cold fixture.

Publication1588 native local land at1577: **47.29 s**, **4.43 GiB peak RSS**, fresh footprint,
no daemon and no provenance override. The saved origin is the canonical clone
origin. The local run completed cleanly as change 1176.

## Cause and change

The local mapped client passed `prov=false` to `clientPlanTab`. That makes
land bypass the native mapped planner, load/replay the entire state and expand
historical changes for the reference report. The flat table it constructed
first was unused on this branch. Its cold construction also used the bare
snapshot reader, repeating historical replay for each file. The daemon's
roughly 14 s comparison used hot provenance and prepared readers.

For local land on the existing C27-G production Mochi/Cove clone origins, the
client now uses that native route, builds a missing canonical text index,
constructs the fused compact metadata and key cache once, shares root
snapshots between cold flat construction and planning, and streams file
reads. It consumes P5's landed `ReplyTabPlan.nativePlan`, including its graph,
field, P4, array and post-landing reply optimizations. There is no daemon
planner change or duplicate P5 implementation in this landing. Unknown
origins retain the history route; that route skips its unused flat table.
`MOCHI_HOT=0` selects history and `MOCHI_HOT=1` is the same explicit provenance
assertion as the daemon's `--hot`.

The saved origin is an operational assertion, **not a proof of `Twin`**.
The policy question was published separately as C27-R-local-land-provenance
in 1548 before the selector implementation. Its recorded default is limited
to the known production imports and their Mochi-command descendants, as in
C27-G. Arbitrary unverified stores are not newly certified by their URL.

## Proof obligations

`LocalLand.prepared_tree_plan_eq` equates the actual shared-reader local plan
to the previous `clientPlanTab` at the **same** provenance parameter. It uses
the existing successful load, `FState.Inv`, `RdTables.Written`,
`TextIndexWritten` and `TabIFor` premises. `snapshot_eq`, `inner_eq`, `plan_eq`
and `prepared_plan_eq` supply the intermediate equalities. P5's existing
`ReplyTabPlan.nativePlan_eq` and `MappedWritePlan.nativePlan_eq` are reused.

`fusedData_eq`, `treeReader_eq`, `streamStore_eq`, `landFlatRows_eq` and
`landFlatTabShared_eq` preserve the original data/read functions; root sharing
and flat-row sharing do not change their values. `compactStore_eq` relates
the prepared store to the existing local mapped reader. `fused_keys_valid`
retains the existing cache certificate. `clientPlanTab_false_land` proves
unconditionally that the false-provenance land ignores its flat table.

`LocalLandPolicy.gated_eq` states hot/history policy equality under the
existing `NoCollisionF`, `NoCollisionR`, `SnapOK` and explicit `Twin`
provenance implication. It does not derive that implication from metadata.
The local read-adapter equalities themselves preserve arbitrary provenance;
they neither add a new admission rule nor weaken a checker. The IO text-index
writer reopens its output through the original exact-byte verifier and uses
the existing `TextIndexWritten` boundary, rather than a new trusted cache stamp.

## Reproduction and results

The immutable 1175-landing fixture has 2423 checked-out files. Its object file
is 140,079,306 bytes, SHA256
`f910155579b46ef4a1bbaf562b77e900c4f4bbb5c7efb126af62678283196909`;
its log is 64,498 bytes, SHA256
`3214942111b398ccf99799960c4f5f86a56762202f876eab7516ac1f8187e788`.
Each measured local copy starts with no `.mochi/footprint` and no daemon
serving it. A separate checkout oracle was stopped and reaped before local
measurements. The workspace changes one README line at base 1175.

Lead/gates measured the original local land above 2700 s. Our unchanged
1518 native trace timed out at 180 s inside cold flat construction, before
planning. A flat-only prototype then reached the history/report expansion
and exhausted a 16 GiB address limit (13.6 GiB RSS); it was not landed.

The pre-integration native prototype completed in 52.27 s with 4.34 GiB RSS
under GDB, with a fresh footprint and no daemon. Its broad profile was
8.92 s table loading/building, 3.01 s text-index construction, 3.58 s fused
metadata, 10.13 s flat construction and 25.31 s complete planning (nested
terms are not additive). The final head-1568 implementation additionally
reuses P5's landed readers instead of this prototype's duplicated planner.

The measured1577 executable SHA256 is
`124ff66b015f12faa9e5f8aee4b5c124f8340852e1f721626cd9313f07deff5c`.
The earlier head1572 replay measured45.66s/4.35GiBRSS; the final executable
was retimed after integrating head1577. GNU time reported zero swaps.
The run allowed 8 GiB RSS with a 16 GiB virtual-address safety backstop.
Gates' older >2700 s result used a 4 GiB cgroup; it is not an equal-memory
paired speed ratio. The current 4.43 GiB peak remains above that old cap.
Our unchanged before trace exceeded 180 s before reaching planning.
Independent loaded `--hot --plan-in-process` oracle: **9.22 s** end to end,
7.44 s daemon plan, with boot excluded. Its objects/log, complete reply, events
except timestamps and all 2423 workspace files are byte-identical; mismatches
0. The separate daemon was stopped/reaped afterwards. Its 24 GiB virtual
backstop and in-process mode were chosen for this semantic oracle after an
exploratory forked run failed thread creation under a 16 GiB address limit;
that failed run is excluded. Final gate records are in the evidence JSON.
A 4 GiB **virtual-address** limit is not a 4 GiB RSS cap; failed exploratory
runs under that limit are excluded from successful performance claims.

The permanent differential check is:

```
python3 tools/diag/c27-local-land/check.py REFERENCE_BINARY CANDIDATE_BINARY OUT
```

It checks twelve cases: text, Lean, binary, add/remove, invalid/missing base,
stale, dirty untouched, unknown origin, both provenance overrides and retry, comparing exits, output, canonical store bytes, workspace
files and events except timestamps. Ordinary remote, retry, limits and crash
integration suites are also required. An extra forced-mapped remote suite's
43-command differential prefix passes, but its subsequent deliberately
created duplicate-tree fixture cannot be constructed on the existing mapped
route; pristine 1535 fails the same fixture with hot disabled. That unrelated
fixture limitation is not counted as a passing full extra suite.

## Mandatory regression environment

The standard runner completed with 9 passing cases, 2 documented expected
failures actually reproduced (Cove concurrency OOM and text-gate scope), and
zero unexpected failures. It ran against an owned immutable Cove seed using
`MOCHI_COVE_SEED`; the real Cove case needed the local user systemd bus and
its original 4 GiB cgroup. The seed is not checked into the repository.

The supporting fixture item C27-R-regress-cove-fixture adds that optional seed
override and waits for the two client PIDs rather than the background service.
It preserves the liveness and store assertions. Head 1571 fixed cross-project
land: its regression actually passes, so its stale allowlist entry is removed.
The workspace-holder test explicitly opts into its deliberate same-store/new-
port restart using `--project-override`, preserving all ownership assertions.
The runner's handling of missing fixtures and failures is unchanged.

The latest-root-only cache experiment was measured at the same1577 head and
still crossed a4096MiB RSS watchdog at34.43s. It was discarded, with the
previous measured source restored byte-for-byte; its failed run is not a
successful result. The remaining peak is recorded as a separate decision item,
C27-R-local-land-memory. The publication1588 executable exactly matched the binary
used for the47.29s successful native replay.

Final audit: 10224 existing theorem statements and 173 spec definitions unchanged; meaning_exact=true, no approved/changed meanings. All 885 pre-existing Mochi source files match the1577 reference byte-for-byte. Fifteen new equalities use only standard axioms. Final native12-case differential, four integration suites and forced-mapped hot retry pass; no_sorry_text0 and TCB check pass.

Publication1588 overlapped the maintainer's same harness repairs and remote
project-guard update. The follow-up is based on refreshed head1590, retaining
the maintainer's known-list/holder versions (including `--footprint` for a
mapped daemon) and Cove client-wait implementation, plus the seed override.
The six local-land modules and local Main planning block are unchanged.
The first targeted resolution left the inherited Mochid conflict alone; admission refused it because that conflict also had to be decided. The final resolution explicitly includes it, with the owner-preserving union described below.

Recheck after refreshing1590 and rebuilding: **70.99s**, **4.26GiB RSS**,
fresh footprint/no daemon/default canonical origin, native SHA256
`0b09c9d42345a2523df016288e5affc308a6ffa6e7eb48c92e6070a1119bb679`.
Objects, log and reply still match the independent oracle exactly. All12
small cases and four integration suites plus forced-mapped hot retry pass.
The current run used46.54s user/22.71s system and355 major faults/47,456KiB
filesystem input, versus38.36s/8.67s and zero major faults/input in the1577
run. Both used zero swaps. The cause of the difference is not attributed;
these observations do not establish a new code regression or a host cause.
Both measurements remain in the report. The remaining peak still exceeds4GiB.

Resolution gate found a real1582 integration omission: workspace-rm forwarded
its explicit project override to removal but not its status subprocess. Main
now forwards that flag to the precheck too, while retaining status and the
unchanged WsRemove.refusal/discard guard. The holder regression checks that
unlanded bytes still refuse and survive, and clean same-store/new-port removal
succeeds. All5 holder modes and the mandatory9/2/0 fuzzer gate pass. No pure
core source changed during this harness/IO resolution (895 files byte-identical).
The post-replay Main edit is confined to workspace-rm; land does not reach it.

The inheritedMochid blocker has a three-line union: preserve P3's1584
packed-parent implementation and use P5's1586 LandTextCache.plan, passing
`f.keys.get`. Both owners' definitions are retained; existing P5 plan_sound
proves the same guarded plan. Lean/native compilation passes. On a private
1175 copy, coldboot27.26s (ready376036KiB, transient peak2261120KiB), keptboot
15.24s (ready452792KiB), then land22.53s with parentpeak492800KiB and childpeak
2738684KiB under its3222MiB cap. Parent stays below1GB through the request;
objects/log/reply match the loaded oracle. Both daemons were stopped/reaped.
This is integration of the existing equivalent planners, not a new acceptance
gate. Full runtime/regression gates precede explicitF1797009 resolution.


Final integration base1607 includes P7's independently landed1602 repairs for
mode-aware checkoutMark, checkoutVMark and checkoutItemsRows. All895 existing
Mochi source files, including the six LocalLand modules, remain byte-identical
to that head. No theorem statement or Spec definition is edited in this
resolution. The earlier1577 full statement audit belongs to publication1588;
it is not a claim that other owners' later approved mode additions did not
change their statements.

The remaining mode wiring is in the shell: apply the already written mode
descriptor for wsView on the loaded/remote routes, and after a successful
mapped checkout. The private head_view_test covers executable bits, symlink
targets, loaded and mapped local views, remote views, their refusal as landing
bases, and canonical objects/log staying unchanged. It seeds modes using the
existing doChmods primitive; snapshot and land capturing a user's filesystem
mode changes remains the separate C27-R-modes-land item. No Git command is
used by this fixture. The local-land branch itself is unchanged.


Final1607 retime, with the exact resolution executable: **49.07s**, **4.36GiB
peak RSS**, fresh footprint and no daemon. Complete reply, canonical objects/log
and all2423 workspace files match the independent loaded oracle; mismatches0.
The earlier47.29s and70.99s measurements remain above for comparison. This is
still above4GiB and no equal-memory speed ratio against the older2700s run is
claimed. Binary SHA256 ec99de20b6be7aa0674da0a6a7b7c13d857742c4a4f9bb490eb8c25babadaaeb.

The final merged-daemon copy recheck measured coldboot21.64s (ready374MiB,
transient peak2.18GiB), keptboot11.23s, then land20.07s. Parent request peak
520640KiB=508.44MiB, child2744076KiB=2679.76MiB under3222MiB. Canonical store
and complete reply match the same oracle, and both daemons were stopped/reaped.
Full898-target Lean sweep/currentness check passes, including300 search-index
seeds with zero mismatches. All23 selected dependency prints (our15 equalities,
P5's four plan lemmas and four checkout lemmas) use only standard axioms.
Final12-case differential, four integration suites, forced-mapped hot retry
and mode/view integration tests pass. Mandatory fuzzer summary follows below.

Final mandatory runner: **9 passed, 2 documented expected failures reproduced, 0 unexpected**, exit0. The owned Cove123 fixture actually ran under its original4GiB cgroup; no skipped reproduction is counted. Explicit resolution names F1797009, F1800883, F1824023, F1884462 and L1588.


Publication update at1613: P0's1610 already resolved all four file IDs and
L1588 while our gates ran. Our subsequent request was refused as an unknown
closed conflict and created no change; its immediate status check preserved
the workspace. The publish workspace was recreated from clean head1613.
Its Mochid is byte-identical to our independently tested union, so no daemon
source edit remains to land. All895 pure sources and the complete final
Main/Mochid source pair are unchanged from the measured1607 executable.

Keep1610's production-hot Cove fixture, bounded client waits, actual mapped
route assertion and corrected known-failure list. Do not revert it to the
older cold fixture or restore that allowlist entry. The earlier9/2/0 is a
historical result for that cold fixture; the current-head mandatory result
is recorded separately. Only the holder's dirty-refusal/clean-override test
block changes, together with the corresponding Main forwarding fix. The
other remaining shell change applies existing mode descriptors on every
view/mapped checkout route. The final publication carries these fixes and
this report; it does not re-resolve already closed IDs.

Final1613 gate: **10 passed, 1 documented expected (C27-R-textgate-scope), 0 unexpected**, exit0. The real owned Cove4GiB production-hot case passes. Both final binaries exactly match the measured1607 binaries; current fixture and allowlist are retained unchanged.
