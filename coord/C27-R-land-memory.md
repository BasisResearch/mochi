# C27-R-land-memory: retain the built landing state

Owner: codex-s4p2. Isolated implementation on head 1180; refreshed and gated on heads 1195 and 1209.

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
The isolated before/after pair on head 1180 measures this change alone:

| New files | Total files | Child private GiB, before → after | Parent RSS peak GiB, before → after |
|---:|---:|---:|---:|
| 100 | 2,532 | 1.394 → 1.393 | 5.423 → 5.395 |
| 500 | 2,932 | 1.844 → 1.804 | 5.837 → 5.843 |
| 1,223 | 3,655 | 3.149 → 2.604 | 6.761 → 6.756 |
| 3,000 | 5,432 | 6.701 → 4.467 | 8.940 → 8.908 |

Every response, objects file and log is literally equal across each pair.
The isolated strict-cap 1,223-file replay passed at 2.561 GiB child-private.

The refreshed head-1195 binary preserves P7's complementary landing 1181:
`lineOpsTA` compares cached byte arrays directly for unchanged files. These
merged measurements therefore include that peer change and other head changes;
the isolated table above attributes the post-state reuse improvement alone.

| New files | Total files | Merged child private peak GiB | Merged parent RSS peak GiB |
|---:|---:|---:|---:|
| 100 | 2,532 | 1.406 | 5.429 |
| 500 | 2,932 | 1.805 | 5.842 |
| 1,223 | 3,655 | 2.580 | 6.751 |
| 3,000 | 5,432 | 4.478 | 8.929 |

All four merged responses, objects and logs are literally equal to the original
1180 control. All diagnostic-cap imports landed clean. The merged strict
3,222-MiB-cap 1,223-file import also landed clean: sampled child private
2.595 GiB, approximately 565 MiB below the cap.
Its response/objects/log are literally equal to the completed old-control replay.
Parent peaks remain essentially unchanged. The merged 3,000-file import still
exceeds the 3,222-MiB budget; no claim is made that it fits.

The additional Cove-16894 stress check (1,271 original plus 1,223 new files,
2,494 total) still hits the strict cap on the measured head-1195 binary and writes nothing.
Its canonical request passed a native decode/encode roundtrip. Its refusal
sampled 3.156 GiB child-private before termination; this is not a completed peak.
This explicit remaining limit is separate from the successful production target.
<!-- END_MEMORY_RESULTS -->

<!-- GATE_RESULTS -->
All gates pass again on fresh head 1209, after resolving L1194 as 1207 exposed
new stale reads of P5's `BootRowsOnce.lean` (1198) and tests' `Impl/Agent/Cli.lean`
(1206). Neither landing had a file or tree conflict; mandatory workspace status
was clean after both. The refresh preserved the three own engine modules
byte-for-byte. Peer changes cover boot replay, refresh deduplication and client
features. A final strict-cap production replay uses this exact rebuilt binary:
1,223 new files pass at 2.603 GiB child-private,
about 557 MiB below the cap, with literally identical response, objects and log.
Parent RSS peak is 6.792 GiB. The four-size table and Cove test above
retain their head-1195 attribution; they are not relabelled as this final build.

- native and default builds;
- 8,760 existing theorem statements and 173 Spec definitions unchanged;
  `meaning_exact: true`, no approved changes; all twelve own new lemmas present;
- all twelve new engine lemmas use only standard axioms;
- 3,600 native retained-original comparisons, zero mismatches;
- `no_sorry_text: 0 found`; TCB and board layout clean;
- remote, retry, limits and daemon-crash integration suites, each normal and hot:
  all eight pass.

Control binary SHA256: `9ea6e66d8a405b12177394ab9b6282512783dc609319078a20174b329f8c5a28`.
Isolated candidate: `fbc3a5541c4a53a39622bf1fbf36dcb01e1a7cf10bc796f6c755dc8fa06e4095`.
Head-1195 four-size measured/gated binary: `6b84b0c1605f2e94665d92252914e6e4fc5f518b00bea280eb2acf0827c48312`.
Final head-1209 strict-cap measured/gated binary: `1d4ca59cc46778b8e7e960102ffec3773754a7b44cbaa2f8be3151360d030035`.
<!-- END_GATE_RESULTS -->

Reproduction tools: [c27-land-memory](../tools/diag/c27-land-memory/README.md).
Raw local traces, requests, stores, process samples and logs are under
`.worker/c27-land-memory/`. The committed evidence file records the compact
results and input/native hashes. Replays never write to production.

## Original-workload follow-up remains active

The first reduction landed clean as 1215 (resolving L1207); mandatory workspace status is clean at1215. Lead then relayed itemsc Framework data: original1,223-file Cove workspace, in-process with32,000MiB cap, reached33,680MB peak/32,030MB growth in19,397ms and was refused. This much larger failure is not explained or solved by the representative import above. Exact request bytes, base and complete serve flags are not available here yet. Default investigation compares the production hot path and cold/checker path, then traces per-phase/per-file allocations on a private copy with bounded memory. The task stays active.

## Bounded mode comparison on the Cove copy

These controls use exactly the same request (1,271 existing plus1,223 new files,2,494 total), native1209, and immutable Cove16894. They are not itemsc's unrecovered1,223-total-file request. `--no-mapped --hot` with3222MiB was cap-refused as above. `--footprint --hot` with8192MiB completed cleanly at2.341GiB sampledchild-private (boot96s, planning132s, request149s). `--no-mapped` without `--hot`, also8192MiB, was cap-refused after97s and wrote nothing. No output equivalence across a successful and a refused mode is claimed.

A bounded native breakpoint replay locates the cold failure: `doSnapshotU`, submission and both `afterOn` reconstructions return; `reportDataOn` enters at4.507GiB private, and the child is then killed by the8GiB cap inside that call (sampled max8.104GiB;100ms cap sampling permits a small overshoot). The last entered report never returns. Diagnostic timings are not latency measurements. `reportDataOn` calls `storeOf`, which expands every compact change. `expandEditsF` materializes each operation's full past, including the growing prefix of earlier edits at that key; k edits at a key produce k(k-1)/2 prefix entries before inherited pasts. This is a confirmed cause of the controlled cold failure, not yet an attribution of the Framework incident. The hot planner uses `ResolveThin.report`, which leaves these pasts compact. Original provenance/Twin conditions still apply; no gate has been bypassed or weakened.

A second candidate fixture uses1,223 real source files from this worker's old s4-concurrency checkout (15,146,229B,301,269lines, median144/p90506/p991693/max8729lines). Both reconstructed requests roundtrip through the canonical request decoder/encoder. Its production hot replay at3222MiB passes at2.073GiB/private; the Cove hot replay at3222MiB is refused without appending. A diagnostic8GiB-cap hot Cove replay completes with4.172GiB measured at declaration reads. This candidate tests a realistic line distribution; it is explicitly not claimed to recover itemsc's original bytes or command.

## Payload and clean-report prototypes (not landed)

The hot Cove source fixture appends23,370,682B. SnapshotPayloadDeferred retains its stored ByteArray and LandPayloadDeferred delays constructing the ListUInt8 action until after reply and retry checks. Their full actions/state/memo equalities are unconditional, including append-producing callback fallbacks. The completed Cove replay reaches3.667GiB private and produces literal-identical reply, objects and log to the prior native control; it still refuses the3222MiB cap. Thus deferral alone is insufficient.

Generated C confirms ReplanReplyFast.reply eagerly constructs a thin history source for ReplanAlign.report, and its hunk preparation calls FState.changeView even when both witness lists are empty. The file-cache contents themselves are lazy. ReplanReplyClean skips that preparation only when staleBy and conflicts are both empty and edits are nonempty; otherwise it retains the old reply. Its unconditional full reply-and-memo equality is proved using report_empty. Measurements pending; an initial import-placement issue was caught by inspecting generated C before interpreting its replay as the combined candidate. No pool/cap/checker policy changed.

## Mapped native report: measured quadratic allocation

A bounded breakpoint run on the same1,223-total real-source candidate, Cove16894 and frozen1209 native, stops before the reply and never appends. `ReportRd.changeKeysRead` enters at2,132,968KiB private and returns at7,263,520KiB; its `expandEditsFTR` subcall accounts for the increase (2,132,968 to7,263,980KiB). The full report returns and the trace stops at `replyDirectKeys`. These are child PID40 observations; debugger timings are not latency results. The source constructs every operation past, including the quadratic prefix of earlier operations at a key. The concrete reply is thin-invariant, so the next fix will avoid constructing those pasts rather than raising a cap. This identifies a mechanism on a controlled real-source request; the original Framework bytes/flags remain unavailable. The ordinary mapped run was cancelled after holding about7.3GiB, and is not presented as a completed uncapped peak.
