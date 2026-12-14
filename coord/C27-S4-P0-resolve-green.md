# Resolve candidate and P7 handoff

The exact failed head1203 Cove prefix and edited resolve workspace now resolve successfully in the local candidate. All six checks pass: exit, reply, stderr, objects, log and workspace base. This is a focused replay, not the pending full same-binary comparison.

| Version | Resolve seconds | Parent peak kB | Child peak kB | Checks |
|---|---:|---:|---:|---|
| Loaded head1203 reference | 60.567 | see full1203 report | see full1203 report | successful clean16901 |
| Mapped head1203 baseline | 605.940 | see full1203 report | see full1203 report | time cap, no writes |
| Indexed item candidate | 216.702 | 856432 | 5586404 | six checks, mismatches0 |
| Indexed items plus read-side admission, base1240 | 198.960 | 846664 | 3451880 | six checks, mismatches0 |

The candidate remains about3.29x the loaded1203 reference. Its aggregate peak RSS was4226632kB and PSS3638951kB. Parent margin does not certify a1GB worker bar.

Fresh1253 revealed the newer lead assignment giving resolve speed to P7. **This landing adds only the helper modules and evidence; it does not activate them in Mochid.** P7 owns the production route and final measurement. Its landing, followed by the complete comparison, must remove the resolve and downstream mismatch rows. P3 proceeds with claim/release and remaining forge/search/special reads. Loaded remains default.

`Mochi.Foot.ResolveItems.source_eq`, `items_eq`, `extraQuick_eq`, `callbackQuick_eq`, `actsQuick_eq`, `tryQuick_eq`, `rrActionsQuick_eq` and `planRRQuick_eq` identify the new indexed item path with the old one for arbitrary reads. `Mochi.Remote.RdMachine.resolveSnapshot_eq`, `planResolveIndexed_eq`, `planResolveIndexed_sound`, `planResolveAdmitted_eq` and `planResolveAdmitted_sound` retain the existing valid-load, state invariant, reader agreement, key-cache validity and table contracts. Read-side admission uses the existing `admitRd_sound`; a failed admission keeps the old guard fallback. No existing definition or theorem statement changes; standard axioms only.

The frozen wired candidate passed the full1429-job build/default build, all13 default/loaded-hot/mapped-hot runtime suites, reuse, text0/TCB/board, P7routes158checks0, tableU, snapshotU HTTP and two native certificates, six prefix cases, publication18checks0 and tiny51requests per mode/274checks0. Inventory8529oldtheorems and173Spec definitions unchanged; all497 added proofs at that base use standard axioms. The mapped remote suite's first timing-sensitive body test returned408; its complete unchanged rerun passed. The original failed log is retained.

Machine-readable receipts, exact source/binary hashes and assumptions: [C27-S4-P0-resolve-green.json](C27-S4-P0-resolve-green.json). Local raw evidence is under `ws/s4p0-resolve-indexed/.lake/{indexed-integration,resolve-replay}` and the first-stage replay under `ws/s4p0-green/.lake/resolve-replay`. No caps, expected replies or byte comparisons were relaxed.

The full Cove U reference remains mapped162.968s versus loaded40.330s,4.041x slower. No new U timing or full-matrix green is claimed here.

Final helper-only landing validation after refreshing to1253: full1431-job build38.566s, default build0.745s, all five default suites, reuse, text0/TCB/board, P7routes158/0, snapshotU HTTP/native2, prefix6/0 and publication18/0 passed.8529oldtheorems/173Spec unchanged;533added proofs standard. No Mochid edit. The pre-existing C31-G7-incremental-flat board layout was normalized with every JSON field preserved. Raw logs: `.lake/library-head1253`.
