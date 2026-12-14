# Resolve: forced phases and exact replay

P7, `codex-loaded-reads`. This is a local rebuild and private loopback replay,
not a timing of the published production executable. Source controls are head
1233 and head 1253; the history was pulled from production through 1233.

The fixture uses real native CLI operations: add a probe, create Alice/Bob
workspaces, land their different nonempty edits, refresh Bob, and write a merged
resolution. It retains all four actually open IDs, including two historical
stale landings. Its immutable data head is 1237, with 2,608 tracked files,
1,717,559 edits, and a 28,192,179-byte native resolve request. Every replay starts
from the same objects/log/validated flags bytes. No benchmark writes reach
production. This is the production Mochi history, not P3's full Cove matrix.

## Rank before changing code

The profiler consumes each result in IO before reading the ending monotonic
clock. It profiles the current `ResolveContext.callback` and
`ReplanReplyFast.reply`, rather than the older reply implementation.

| Current loaded phase | Seconds | Interpretation |
|---|---:|---|
| Named-item work: preflight plus callback | 6.896 | 3.312 + 3.584; largest measured group |
| Complete reply | 5.302 | Includes the 3.584 callback; do not add it twice |
| Post-retry safety | 2.586 | Remaining cost |
| Build graph reads | 2.283 | Remaining cost |
| Snapshot and land | 1.492 | Remaining cost |
| Shared scenes | 0.550 | Remaining cost |
| Landing report | 0.481 | Remaining cost |
| P4 workspace | 0.441 | Remaining cost |

The separate callback attribution probe ranks the numeric inode scan at
1.101 s, dropped-file context at 0.793 s, selected landing rows at 0.604 s,
tree conflicts at 0.216 s, and the live-file listing at 0.132 s. These are
attribution probes with different sharing, not additional full-RPC phases.
The full initial loaded RPC took 23.822 s, including a 21.883 s plan; boot/load
is setup and excluded. After the live-inode change, the selected preflight
probe fell from 3.312 to 2.712 s. The callback probe was essentially unchanged
(3.584 to 3.566 s).

## Changes and proofs

* `LiveConflicts.listed_eq`, `bound_eq`, `from_eq`, and `conflicts_eq` enumerate
  live inodes in exactly the old numeric order, including duplicate removal,
  the strict bound, and the invalid-tree fallback. The existing definitions
  stay in place; compiler equalities select the new implementation.
* `ResolveSelected.items_eq`, `validate_filter`, `extra_eq`, `callback_eq`,
  `prepared_eq_Q`, and `acts_eq` select named rows before constructing mapped
  items, reuse the already proved cached write/ancestor queries, and preserve
  the complete old action list, first unknown-ID error, order, and `open_by`.
* `ReplyRd.showKeyCached_eq`, `staleJ_eq_paths`, `reportJ_eq_paths`,
  `reportLines_eq_paths`, and `landEvents_eq_paths` share the existing path
  renderer's live-file listing lazily within each rendering call.
* `ReportRd.staleF_eq_early` rejects already-seen changes before constructing
  and scanning their write paths, preserving the complete witness list.
* `resolveReadStore_eq`, `resolveReaderSnapshot_eq`, `planResolveSnapshots_eq`, and
  `planResolveSnapshots_sound` give resolve the existing refresh reader for
  compact, framed historical snapshots and request-local base/head sharing.
  `planResolveSnapshots_admitted_eq` reuses P3's read-side admission and the
  unchanged guarded fallback, without changing P3's helper definitions.

The first four groups are unconditional equalities, including arbitrary reader
values, duplicate IDs and malformed inputs. The last group uses the existing
`RelF2`, `InvSnap`, `KeyCache.Valid` and `TabIFor` premises. Cache provenance and
all admission/cap checks remain the existing contracts. There are 24 new
theorems, using only `propext`, `Classical.choice` and `Quot.sound`. No existing
theorem statement or Spec definition is changed. Head-tree memory work remains
with its owner; memory changes between source heads are not credited here.

## P3 resolve mismatches

P3's head-1203 table reports three resolve differences: loaded succeeds in
60.567 s and mapped reaches the 600 s cap (605.940 s), without writes. Four
downstream pull/base/store differences follow that failed resolve. The 64-row
summary found 60 cap/refusal differences and four downstream byte differences,
with no independent wrong-byte defect identified.

The same failure was reproduced on this current production-history fixture:
the unmodified head-1233 mapped reader refused after 601.350 s, without
changing objects/log. Native stack samples found repeated tree flattening in
reply paths, old selected-row write scans, and repeated whole-change decoding
for per-file historical snapshots. Each is addressed above. Interrupted
diagnostic pilots are retained as incomplete observations and are not counted
as successful timings. The focused result does not certify P3's entire Cove
matrix; P3 still owns that rerun and the default-reader decision.

## Measurement protocol

`tools/diag/c27-resolve-speed/fixture.py` makes the fixture using native Mochi;
`pairs.py` runs five alternating before/after, after/before pairs. Both use
fresh private store data copies. The replay clock waits for the complete HTTP
body, with one planning child, one request, no replan, and unchanged 600 s caps.
A successful arm must close all four IDs and match the complete reply,
objects/log, and synchronized flags bytes. Mapped delivery additionally checks
the first real log read after acknowledgement. Kernel waited-child peak RSS is
the maximum individual process high-water mark, not an aggregate process-tree
RSS. The evidence JSON records source/binary/request/store hashes and journals.

The first source-1233 five pairs were byte-identical throughout, with median
HTTP 24.714 → 24.124 s (2.39%) and plan 22.702 → 21.918 s (3.45%). Two of five
pairs regressed: this is a modest, mixed loaded-mode improvement. The final same-head cohort is below.


## Five alternating pairs at the same source head

Both loaded controls were rebuilt from head 1253. The final head-1267 mapped
admission integration does not run in this loaded cohort; the native C for
`LiveConflicts` and `ResolveContext` is byte-identical between the measured
candidate and the final source. Peer queue/flat-prefix changes at 1267 are
preserved and are not included in this performance claim.

| Pair | Order | Before HTTP s | After HTTP s | Before plan s | After plan s |
|---|---|---:|---:|---:|---:|
| 1 | before/after | 33.813 | 32.546 | 30.978 | 29.730 |
| 2 | after/before | 24.729 | 24.051 | 22.890 | 21.937 |
| 3 | before/after | 31.082 | 22.810 | 29.038 | 20.811 |
| 4 | after/before | 26.210 | 24.435 | 24.534 | 22.117 |
| 5 | before/after | 25.865 | 27.626 | 23.932 | 25.257 |

Median HTTP **26.210 → 24.435 s** (6.77%); median plan **24.534 → 22.117 s** (9.85%). Four pairs improve and one regresses. Median individual waited-child peak RSS is 6,313,940 → 6,266,640 KiB (about 6.02 → 5.98 GiB). The median of individual pair HTTP ratios is 0.9625; it differs from the ratio of medians. All ten complete replies, objects, logs and flags match byte for byte. These are shared-machine measurements, with visible timing variation.


## Final mapped resolve and gates

Final source **1267**, including P3's existing read-side admission: **68.727 s HTTP / 62.212 s plan**, clean1238, all four IDs closed. The reply, entire objects/log and synchronized flags are byte-identical to the loaded oracle; the first log read after acknowledgement already sees1238. Peak individual waited-child RSS is **5,716,044 KiB (5.45 GiB)**. Memory is reported, not claimed to meet the1GB worker bar.

The intermediate1253 candidate completed the same request in124.300s, at8,151,556KiB maximum individual RSS, with exact bytes. The baseline1233 mapped run hit its unchanged600s cap after601.350s and made no durable writes. These mapped comparisons cross source heads and include peer work; they diagnose the refusal and validate the final result, rather than assign the entire speedup to P7. P3 retains its original full Cove fixture and is asked to rerun the full matrix with this route. Loaded remains the default.

Gates: native1268/default621 builds; **9,088 existing theorem statements and173 Spec definitions unchanged**, exact meanings,24 additions with standard axioms only;312 live-inode plus416 whole-planner comparisons;560 atomic resolve checks across local/loaded/mapped/socket (including nested binary nonempty sides, failed resolve and retry);158 CLI differential checks;18 publication/freshness checks; retry, limits and crash suites; `no_sorry_text:0`; TCB91entries/110files; board307records. All report0mismatches where applicable.

[Machine-readable evidence](C27-R-resolve-speed-evidence.json) contains raw pairs, receipts, journals, binary/data hashes, memory scope, theorem inventory and assumptions. Reproduction commands are in [the harness README](../tools/diag/c27-resolve-speed/README.md).

Final source preparation: official Mochi carry to head1267, then successful
refresh to1268 with every edited code hash preserved. The fresh1267 control
confirms all five modified library modules contain only this task's changes;
peer QueueBytes and flat-prefix persistence changes remain intact.
