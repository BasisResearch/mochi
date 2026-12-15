# Local land on a production-sized clone

Owner: codex-s4p2. Integration base: 1577. No production write or box change.

Final native local land: **47.29 s**, **4.43 GiB peak RSS**, fresh footprint,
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

The final native executable SHA256 is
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
C27-R-local-land-memory. The final built executable exactly matches the binary
used for the47.29s successful native replay.

Final audit: 10224 existing theorem statements and 173 spec definitions unchanged; meaning_exact=true, no approved/changed meanings. All 885 pre-existing Mochi source files match the1577 reference byte-for-byte. Fifteen new equalities use only standard axioms. Final native12-case differential, four integration suites and forced-mapped hot retry pass; no_sorry_text0 and TCB check pass.
