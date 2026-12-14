# Fresh-head daemon build verification

The missing `Mochi.Foot.CompactOnce` import was removed in change **1061**. Fresh workspaces at head 1073 and head 1075 build from tracked sources, with no old workspace Lean file copied into either. `CompactOnce.lean` is absent and unimported; all 1,869 project imports have source files.

At1073, the full Mochi module/native build completed 1,315 jobs in 48.468 s. At1075, the current full build completed 1,324 jobs in 27.702s (`LEAN_NUM_THREADS=6 nice lake build`, explicit `mochi mochid mogi leanfacts` and every Mochi module). The only intervening Lean change was unwired `Remote/CkptClone.lean`; every native binary is byte-identical.

| Required suite | Result | Seconds |
|---|---|---:|
| remote-daemon | PASS | 22.836 |
| retry | PASS | 2.002 |
| daemon-crash60 | PASS | 19.674 |
| limits | PASS | 32.411 |
| agent-workflow | PASS | 52.049 |

The agent workflow includes the C17 elaborated-facts gate. All four daemon suites additionally pass with `--footprint --hot`. Fresh-head inetd remote, independent upgrade, and mirror mode checks pass. The two negative fixtures make upgrade/mirror helpers exit 37: remote_test now exits 1 with the expected failure message in both cases. Before this change, its `sed` pipelines hid helper failures, and upgrade cleanup itself could return 143 after printing PASS.

`no_sorry_text: 0 found`; TCB file check 80 entries/98 files. This landing changes no Lean source, theorem statement, Spec definition, runtime default, or axiom. Machine-readable timings, source/binary digests and excluded fixture-run details are in `C27-S4-P0-head-build-repair-results.json`.

**Separate existing default blocker:** the actual remote snapshotU regression still passes all 4 checks loaded and fails its first disjoint landing mapped (old F1 refusal).1069 fixes standalone LandU; live `planFoot -> planTableLand -> NativeLand.actsTabKeys` still uses the old gate/snapshot. Exact reproduction is on `C27-R-foot-land-gate` for tests. Loaded remains default.
