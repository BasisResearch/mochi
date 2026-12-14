# C27-R-land-memory: retain the built landing state

Owner: codex-s4p2. Implementation integrated from fresh head 1180.

A landing already builds its post-snapshot state in `SnapshotMemo.doSnapshotG`.
The previous loaded hot path discarded that state, reconstructed it from framed
append actions to merge it, reconstructed it again for the report, then parsed
and replayed the append actions again for retry recognition. The large temporary
values are full serialized objects represented by `List UInt8`, together with
reconstructed change objects and state. Their size grows with the change payload.

A native trace of the production-1140 copy plus 1,223 approximately 13-KiB files
showed private memory rising from 464 MiB before snapshotting to 1,974 MiB after
it, then 3,262 MiB before the first reconstruction's `FState.extend`. A second
reconstruction reached 3,152 MiB before its extend. Reply construction ended at
2,461 MiB; retry reconstruction reached 3,007 MiB; the final tree guard and
encoding stayed below the earlier high-water mark. These are sampled native
phase boundaries, with nested phases; debugger timings are diagnostic only.
An uninstrumented replay at an explicit 3,222-MiB cap reproduced the memory
refusal and left objects/log unchanged. A small-content control adding the same
1,223 paths landed at a sampled 1.70-GiB child-private peak.

`SnapshotPostShared.landResult` retains the snapshot and merge's existing state.
`LandPostShared.landWith` uses it for the report.
`LandCheckedShared.withPost` carries its certificate through retry recognition;
callbacks that append object/log bytes select the original checked path.
`appendEmpty` tests empty appends by inspecting actions and payload emptiness,
without flattening the serialized object. Every original retry predicate, tree
check, generation validation, batch, response and cache value is retained.
The state stays inside one planning attempt and never crosses the child pipe.

Only two imports change in existing Lean files. All existing definition bodies
and theorem statements are retained. The new equalities are unconditional:
there is no new state invariant, cache-soundness premise, collision hypothesis,
logical axiom or foreign primitive. The original planner's assumptions about
store provenance, hashes and the existing fork/pipe/WAL shell remain unchanged.
Resource peaks are measured, rather than a theorem about the Lean allocator.

The twelve new engine lemmas, all using only `propext`, `Classical.choice` and/or
`Quot.sound`, are:

- `SnapshotPostShared.extend_submit_land`, `finish_spec`, `snapshot_spec`,
  `landResult_acts`, `landResult_after`;
- `LandPostShared.landWith_eq`, `landWith_compiler`;
- `LandCheckedShared.appendEmpty_eq`, `withPost_acts`, `withPost_state`,
  `checked_eq`, `checked_compiler`.

The native differential driver keeps the original landing and checked bodies
under separate symbols, so the compiler equality cannot rewrite its oracle.
It passed 3,600 full action/cache comparisons: 1,200 workspace/state cases,
each with ordinary callbacks and callbacks appending malformed object/log
frames. Both reuse (448 workspace/state cases) and fallback (752) executed.
The matrix includes missing bases, invalid states/caches, merge and retry
failures, malformed workspaces and both reply formats.

## Production-copy measurements

The final immutable copy is main 1180, 2,432 existing files. Each workload adds
100, 500, 1,223 or 3,000 files with 100 distinct lines, approximately 13 KiB per
file, preserving every existing file. Thus the 1,223-file import has 3,655 total
workspace files and 16,264,970 new content bytes. This is a representative import;
itemsc's exact original request and command line were not recovered.

The pool is one. Before/after curves use an explicit 8,192-MiB diagnostic cap
to obtain completed peaks. A separate final 1,223-file replay uses 3,222 MiB.
The code's `planChildBytes = 3222 * 1048576` sizes the pool; the separate default
`Limits.landMemBytes` is 8 GiB. Neither policy changes in this fix.

Private memory below is the maximum sampled `Private_Clean + Private_Dirty`
(every 250 ms), a lower bound on the instantaneous peak. Parent RSS is its
`VmHWM`. Child RSS includes shared pages inherited from the loaded parent and
is recorded separately in the evidence; adding parent and child RSS would
count those pages twice. Replays run one at a time, with the same request bytes,
fresh stores and frozen control/candidate binaries.

<!-- MEMORY_RESULTS -->
| New files | Total files | Child private GiB, before → after | Parent RSS peak GiB, before → after |
|---:|---:|---:|---:|
| 100 | 2,532 | 1.394 → 1.393 | 5.423 → 5.395 |
| 500 | 2,932 | 1.844 → 1.804 | 5.837 → 5.843 |
| 1,223 | 3,655 | 3.149 → 2.604 | 6.761 → 6.756 |
| 3,000 | 5,432 | 6.701 → 4.467 | 8.940 → 8.908 |

Every response, objects file and log file is literally equal across each
control/candidate pair. Every diagnostic-cap run landed clean. The separate
3,222-MiB-cap 1,223-file run also landed clean at a sampled 2.561-GiB child
private peak (about 600 MiB of cap headroom); the repeat above measured 2.604 GiB.
Parent peaks are effectively unchanged. The 3,000-file import still exceeds
the 3,222-MiB budget: its completed 4.467-GiB peak needs another reduction.

An additional Cove-16894 stress check (1,271 original plus 1,223 new files,
2,494 total) still reached the 3,222-MiB private cap and was refused. Objects/log
remained unchanged. Its reconstructed request passed a native canonical
decode/encode roundtrip. This remains an explicit limit; the production-copy
1,223-file import target above passes. No uncapped Cove peak is claimed.
<!-- END_MEMORY_RESULTS -->

<!-- GATE_RESULTS -->
All gates pass on the exact measured binary:

- native and default builds;
- 8,760 existing theorem statements and 173 Spec definitions unchanged;
  `meaning_exact: true`, no approved changes, twelve new theorems;
- all twelve new engine lemmas use only standard axioms;
- 3,600 native retained-original comparisons, zero mismatches;
- `no_sorry_text: 0 found`; TCB manifest 86 entries/104 files; board layout clean;
- remote, retry, limits and daemon-crash integration suites, each normal and hot:
  all eight pass.

Control binary SHA256: `9ea6e66d8a405b12177394ab9b6282512783dc609319078a20174b329f8c5a28`.
Measured/gated candidate: `fbc3a5541c4a53a39622bf1fbf36dcb01e1a7cf10bc796f6c755dc8fa06e4095`.
<!-- END_GATE_RESULTS -->

Reproduction tools: [c27-land-memory](../tools/diag/c27-land-memory/README.md).
Raw local traces, requests, stores, process samples and logs are under
`.worker/c27-land-memory/`. The committed evidence file records the compact
results and input/native hashes. Replays never write to production.
