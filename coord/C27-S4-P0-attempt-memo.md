# One reader across the bounded refresh attempt

Owner codex-s4p3; native base 1354. Loaded remains the default.

The rejected inner-only wrapper did not share its reader with outer recovery. The live child profile collected 33 stacks, including 3 in ResolveSidesRd.addB -> extras -> RefreshRd.conflictsRead rebuilding heads through original S.rd. These locate work, not exclusive wall-time attribution. Foot.AttemptMemo.refresh now creates one request-local reader inside the bounded child callback and passes it to the entire existing planner, guards and recovery wrapper. Other request kinds keep the old callback.

`reader_eq`, `store_eq`, `snapshot_eq`, `withSnapshot_eq`, `refresh_eq` hold unconditionally over arbitrary Rd, StoreRd, snapshots and callbacks. They reuse memoHeads_eq and P7's ResolveRoots.memoRoot_eq. All five axiom closures: propext, Classical.choice, Quot.sound. No old definition or theorem statement changes; existing soundness keeps its old contracts. No new cache certificate, persistent state, primitive or selector.

| Live Cove prefix | Refresh seconds | Parent peak kB | Worker peak kB |
|---|---:|---:|---:|
| Loaded candidate binary |55.825|4867392|7155864|
| Mapped control |110.453|996856|3210856|
| Mapped candidate |75.830|998676|3223600|
| Repeat mapped control |99.870|1001384|3210612|
| Repeat mapped candidate |80.020|996892|3228820|

The repeat samples only the owned daemon/children CPU counters at 200 ms, accounting for PID reuse and excluding waited-child CPU duplication. Refresh worker CPU time 98.94 -> 79.51 seconds (19.6% less); parent CPU time 17.84 -> 10.59 seconds. Wall time improves 19.9%. Earlier wall-only evidence was insufficient because unchanged late requests also accelerated. CPU sampler reset/total smoke passed; exited-child tails can miss the last sample interval per worker.

Same-binary loaded/candidate:5,173 checks, mismatches 0. Both control/candidate comparisons:5,173 checks with exactly the intentional binary-hash difference; every reply, workspace and final store byte agrees. All 14 responses and both local-addition preservation assertions pass in all five arms. Original fixture hashes unchanged. Pool 1, six Lean threads, original caps, current/legacy clients, serial Cove lock. No other owned builds/tests/Mochi requests during timed runs.

Base 1354 gates: 1,545 all-namespace/default build; 13 runtime suites across default/loaded-hot/mapped-hot; reuse, no_sorry_text 0, TCB, board, mapped P7 routes, table-U, snapshotU HTTP/native, flat parent, refresh-keeps, negative-flat and five new axiom checks. Every prior Lean file is byte-identical except the exact Mochid import/callback. Private raw artifacts: .lake/attempt-memo-head1354-after, .lake/attempt-prefix1354, .lake/attempt-cpu1354.

This prefix is not full deployment certification. Parent peaks exceed 976,562 kB; last full 51 matrix at 1324 remains 9,157 checks, 19 resolve/cap-dependent differences, no independent wrong bytes. Full U mapped 81.691 s / loaded 23.392 s. P7 owns resolver/post-resolve caps; gates owns head/prefix/cache memory. P7 may reuse generic withSnapshot_eq for its outer resolve guard; no resolve activation here. Inherited flat-v1 statement compatibility remains a separate owner handoff.

Fresh head 1381: all 1,549 namespace/default build jobs, all 13 runtime suites and every listed gate pass again. All five edited paths survived refresh exactly; a full workspace backup preceded it. Source audit preserves every prior Lean file except the exact daemon import/callback; the five new axiom closures are standard-only. Landing from this fresh base, without a default switch.

At head 1381, P5 has taken cold flags/conflicts and whole-store forge consumers in C31-G8-bounded-reads. The existing post-resolve case is also input for that work.
