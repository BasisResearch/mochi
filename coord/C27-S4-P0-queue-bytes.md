# Claim/release memory-cap cause

Loaded claim/release converted the whole objects file to a linked byte list before reporting an unknown obligation. It also read every file before filtering Lean facts. The new native-byte planner filters first and reuses `claimQueueB`/`releaseQueueB`. Both the ordinary and memo planner call sites use it; optimizing only the first leaves the actual write-lane memo path unchanged.

`Mochi.Foot.QueueBytes.queueLean_eq`, `claimB_eq`, `releaseB_eq`, `plan_eq` and `memoPlan_eq` preserve the old functions for arbitrary states, inputs, requests, tables and memos, including errors and the whole returned memo. No invariant or reader assumption is added. Existing theorem statements/Spec definitions are unchanged; standard axioms only.

The serial Cove check uses the exact failed-full1203 mapped prefix at16900 and copies its edited resolve workspace as `bench`. Both modes use the same frozen candidate binary, default caps and pool1. All11 checks pass: canonical unknown-obligation JSON/exit1, exact stdout/stderr, unchanged objects/log and unchanged source fixture. A cap refusal with exit1 fails this test.

| Request | Loaded1203 baseline | Loaded candidate | Mapped candidate |
|---|---:|---:|---:|
| Unknown claim |18.623s, memory cap|2.594s, canonical reply|3.131s, identical reply|
| Unknown release |20.065s, memory cap|2.128s, canonical reply|3.377s, identical reply|

The baseline child peaks were12748644/12964080kB. Candidate loaded child peak4906136kB, parent4745700kB; mapped child1243300kB, parent779416kB. Aggregate peak PSS4922110/1296272kB for loaded/mapped; aggregate RSS includes fork-shared pages. The mapped worker still exceeds1GB. Baseline timing is the prior full1203 run; the candidate arms are a fresh same-binary pair on the16900 prefix.

Candidate base1254 gates pass: full1433-job build/default build,13 default/loaded-hot/mapped-hot runtime suites, reuse/text0/TCB/board, P7routes158checks0, tableU, snapshotU HTTP/two native certificates, prefix6/0, publication18/0, tiny51requests per mode/274checks0. Inventory8529oldtheorems/173Spec definitions exact unchanged; all538added proofs standard. Fresh-head integration validation is appended to the JSON receipt before landing.

Reproduce with `python3 tools/remote/claim_bytes_test.py --bin BIN --fixture COPY --workspace FIX_WORKSPACE --flags-cache FLAGS --out NEW`. It clones the store and holds `/tmp/mochi-footcheck.lock` across both arms. Exact source/binary hashes, all row peaks and gate receipts are in [C27-S4-P0-queue-bytes.json](C27-S4-P0-queue-bytes.json); raw local evidence is `ws/s4p0-resolve-indexed/.lake/{queue-gates,queue-cove}`.

This clears the four baseline claim/release cap differences in the focused check. The full51row Cove comparison remains pending. P7 owns resolve/raw/log/conflicts, gates owns head-tree/flat persistence, and P3 continues the other reads. No independent wrong-byte defect was found. Loaded remains default; no new U timing is claimed (reference mapped162.968s versus loaded40.330s).

Fresh1262 integration also passes: full1436/default builds, all13runtime suites, reuse, text0/TCB/board, P7routes158/0, snapshotU HTTP/native2, prefix6/0, publication18/0 and tiny51pair/274checks0.8529oldtheorems/173Spec exact unchanged;559added proofs standard. Mochid preserves the full fresh1262 source plus only the QueueBytes import and three proved-equal calls. Reuse needed a free private port block, and the axiom inspector needed the standalone FlatIncremental import; original logs retained and assertions unchanged. Gates under `.lake/queue-head1262`.
