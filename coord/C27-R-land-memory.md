# C27-R-land-memory: compact reports and borrow inherited history

Owner: codex-s4p2. First reduction landed as 1215. The follow-up combines 109
standard-axiom engine lemmas, tested in isolation on head 1313 and merged at 1322.

The representative 1,223-total-file Cove landing now completes cleanly under
3,222 MiB in the **default loaded `--hot` mode**, at 2.853 GiB sampled child-private
memory. Its full reply, objects and log are byte-for-byte identical to the old
completed loaded reference, which used 4.186 GiB under a diagnostic limit.
The production-copy 1,223-file landing completes at 1.415 GiB. All eight loaded
file-count controls receive clean HTTP landing acknowledgements, with no cap
or pool-policy change. The exact same-head isolation run is recorded below.

## What planning held

After 1215 retained the built post-snapshot state, the loaded planner still held
serialized prefixes while reporting, expanded a whole thin history into fresh
per-operation values, and touched inherited edit nodes while mapping over them.
Reference-count updates to those shared nodes make pages private after fork.
Those copies remain resident alongside the built snapshot, report and final
unchanged tree/retry admission. A bounded loaded trace saw shape-store private
memory rise from 1,953,784 to 3,167,864 KiB; the later guard replay reached
3,683,640 KiB. These are diagnostic boundaries, not isolated allocator peaks.

The new loaded route:

- retains the snapshot's stored ByteArray and constructs List-byte append actions
  after report/retry work (`SnapshotPayloadDeferred`, `LandPayloadDeferred`);
- skips empty-read staleness work and empty-witness declaration/hunk preparation
  only under checks proved to make their old answers empty (`ReportNoReads`,
  `ReplanReplyClean`, `DeclWitnessLazy`);
- keeps historical labels, dependencies, paths and tree operations while sharing
  the unused line marker (`ReplyShape`, `ReplyShapeWith`, `ReplyShapePlan`);
- traverses inherited edit/key lists with explicit borrowed parameters and reuses
  one marker while its key is unchanged (`ReplyShapeBorrowed`). Generated C reads
  the input list's head/tail without incrementing/decrementing their references;
- validates canonical append framing once in arrays, retaining decoded bodies
  instead of rebuilding a framed List solely to compare it (`BatchShared`).

`LandPayloadDeferred.checked_eq` preserves the complete original action/memo
result, including callbacks that append extra object/log bytes and every original
fallback. `ReplyShapeBorrowed.store_eq` is equality of the entire shape store,
not just membership or final flags. The internal cache invariant is established
from its empty initial value; it is not a new caller premise. Existing tree,
retry, byte, hash, snapshot, generation, WAL and publication checks are retained.

A separate mapped report had a larger quadratic allocation. A key containing k
operations constructed k(k-1)/2 prior-operation IDs plus inherited pasts before
a reply that cannot observe them. On a bounded Cove-16894 trace,
`ReportRd.changeKeysRead -> expandEditsFTR` grew private memory from 2,132,968 to
7,263,980 KiB before the reply. That trace stopped before replying or appending;
it is not a completed old peak or an old latency measurement.

`NativeThin.report` constructs `Thin.expandT` directly. It also uses indexed
declaration reads, one compact historical pass for removed-file checks, one
shared latest-main ancestor query, a current-object span grouping and a cheap
**exactly equivalent** append certificate after deferring the encoded prefix.
`NativeThin.tryLand_eq` proves full `Option (List Action)` equality for arbitrary
readers, caches and inputs. Generic report/callback definitions stay unchanged.
`ReportFlagsThin.report_eq` preserves the entire flags/witness report as the
projection of the old full report, including errors; the existing `rowsFoot`
shell calls that projection. This does not alter publication ordering.

## Inputs and complete loaded measurements

These are explicitly reconstructed representative controls, **not** itemsc's
unrecovered Framework request. Its reported `peak_mb=33680`, `grow_mb=32030`,
`ms=19397` with an in-process 32,000 MiB cap remains external evidence. Exact
original bytes, base, binary and full serve flags remain requested on the board;
we do not claim an exact reproduction or run a 32 GiB shared-host replay.

Counts mean **total workspace files**. The 1,223 real source files contain
15,146,229 bytes and 301,269 lines (median 144, p90 506, p99 1,693, maximum 8,729).
The 100/500 cases use source prefixes; 3,000 adds 1,777 distinct 100-line files,
for 38,829,259 total bytes. Each request supplies the whole workspace: omitted
base paths are removed. Smaller requests remove more old paths, so this is not
a monotone added-file scaling experiment. Native decode/encode checks verify
canonical requests before replaying them.

The immutable production seed is main 1180. The final Cove seed is main 16896:
the original 16894 corpus plus two earlier legitimate controlled landings, copied
together with its unmodified matching saved flags table. Seed/cache manifests
verify the literal source/copy and their hashes. No cache is forged for another
log, and older diagnostic results on 16894 are labelled separately.

All replays use private loopback copies, one planner child, six Lean threads,
and run serially. The 100/500/1,223 cases retain a 3,222 MiB limit; 3,000 uses an
explicit diagnostic 8,192 MiB limit to obtain a completed peak. This changes no
daemon default. Memory below is the maximum sampled `Private_Clean +
Private_Dirty` every 250 ms: a lower bound on the instantaneous peak. RSS HWM is
recorded separately because it includes pages shared with the parent. Parent
and child RSS are not added. No allocator bound is claimed as a theorem.

| Total workspace files | Production loaded child-private GiB | Cove loaded child-private GiB | Cap MiB |
|---:|---:|---:|---:|
| 100 | 1.855 | 1.653 | 3,222 |
| 500 | 1.697 | 1.848 | 3,222 |
| 1,223 | 1.415 | 2.853 | 3,222 |
| 3,000 | 3.267 | 4.714 | 8,192 |

All eight receive `ok=true`, `flags=[clean]`, `exit=0` and a fresh landing ID.
Each complete appended batch passes the official native framing/object/hash
and roundtrip checks: one object, matching submit hash and landing ID, exactly
two log records; old prefixes are checked literally. These are complete RPCs,
not deliberately stopped planning-only observations.

This matrix uses frozen head-1305 loaded binary
`ce2fd31fc29b90f7cc85bdce5a5c52acf8dc2f32ef5beb430f30dc3510dccbe6`.
The 1,223-file Cove point leaves about 301 MiB of sampled private headroom; its
full response, objects and log are literally equal to the old loaded reference.
The parent peak there is 6,455,760 KiB RSS; no loaded-parent memory cut is claimed.
The 3,000-file completed peaks exceed the target budget; no strict-cap fit is
claimed for 3,000 files.

On identical head-1313 source bases, the old loaded route uses **4.182 GiB**
sampled child-private memory (4,384,880 KiB); the new route uses **2.847 GiB**
(2,985,716 KiB), a **31.9% reduction**, and completes under the unchanged 3,222 MiB
cap with about **306 MiB** sampled headroom. The baseline uses an explicit
8,192 MiB diagnostic cap to finish. The full reply, objects and log compare
literally equal. Child planning is 57.444 → 51.692 seconds; complete RPC time is
67.881 → 66.013 seconds. Shared-host single-run timings are not a throughput claim.

The baseline and candidate differ only by the ten new loaded modules and one
activation import; all other existing source bodies match. Baseline daemon SHA:
`41ec6d2ebb2196b7f48866a602e0af101c4598142779591842a8e11d59886903`;
candidate daemon SHA:
`fa1aaba8aa225e25f51a2a981029e369ac4c95e79bb47b58eb84a13b17aefdb2`.
Parent RSS HWM is 6,434,980 → 6,426,544 KiB; child RSS HWM is
6,805,976 → 6,163,064 KiB. RSS includes shared pages and is not the private cap.

The same candidate's opt-in mapped control completes its child in 87.382 seconds
at 2,116,260 KiB (2.018 GiB) private, with the same canonical objects/log. It
still has no HTTP reply after the bounded 15-second post-append grace and is
then deliberately stopped. This is another planning-only observation, not a
claim that mapped publication is fixed.

## Mapped observations and remaining work

Frozen mapped head-1295 child plans show the following results. Cove plans and
the production 3,000-file diagnostic plan finish and append valid canonical
batches; the three production strict refusals leave objects/log **literally**
unchanged. Refusals are not completed or uncapped peaks.

| Total files | Cove mapped child-private GiB | Production mapped result |
|---:|---:|---|
| 100 | 0.507 | strict-cap refusal; no append |
| 500 | 0.886 | strict-cap refusal; no append |
| 1,223 | 2.258 | strict-cap refusal; no append |
| 3,000 | 3.861 | 6.320 GiB, completed diagnostic plan |

The mapped measurement driver may stop only its own daemon after child planning
and a stable complete append; the resulting batch is independently decoded and
checked. Such results do **not** claim HTTP acknowledgement. The Cove-1,223 run
allows 90 seconds after append and still has no reply or saved-flags advancement.
Its 2.258 GiB child peak is a completed plan, not an acknowledged landing. The
older 39-lemma control completed its child in 135,810 ms but hit an HTTP timeout
after 1,810 seconds, after appending the same canonical batch. The flags-only
projection has not demonstrated a cure for that parent delay. This remains a
separate mapped publication/coverage follow-up for P3/P5; this work does not
flip `mappedServeOptIn` or change their pool, commit or table algorithms.

The mapped full-action oracle has an independent retained old entry; its compiler
replacement cannot rewrite both sides. Tests preserve malformed readers, repeated
IDs, missing objects, exhausted reachability fallback, both reply formats and
extra appends. The 232 `some` results include error actions and are not called
232 successful landings.

## Proofs, source scope and gates

There are **109 new engine lemmas**, using only `propext`, `Classical.choice`,
`Quot.sound`, or no axioms. They introduce no new state-validity, cache, hash or
foreign-code premise. Existing mapped agreement/provenance and runtime/compiler/
fork/pipe/WAL assumptions remain unchanged. All old theorem statements and Spec
definitions stay unchanged.

The main complete equalities are:

- `SnapshotPayloadDeferred.finish_eq`, `snapshot_actions`, `landResult_eq`;
- `LandPayloadDeferred.checked_eq`, `checked_compiler`;
- `ReplanReplyClean.reply_eq`, `ReportNoReads.report_eq`,
  `DeclWitnessLazy.witnesses_eq`, `replyWith_eq`;
- `ReplyShape.store_eq`, `ReplyShapeWith.ready_shape`, `ReplyShapePlan.reply_eq`;
- `ReplyShapeBorrowed.sameList_eq`, `samePath_eq`, `step_spec`, `go_eq`,
  `compact_eq`, `store_eq`, `store_compiler`;
- `BatchShared.batchOf_eq`, `actsPlan_eq`, `fromActs_eq`;
- `NativeThin.report_eq`, `reply_thin`, `callback_thin`, `declReadsIndexed_eq`,
  `replyIndexed_eq`, `landCertified_check`, `checked_eq`, `tryLand_eq`;
- `LandDrops.byData_eq`, `own_eq`, `LandSpan.ops_eq`, `spanTab_eq`,
  `LandAppend.attach_acts`, `attach_check`, `ReportFlagsThin.report_eq`.

The two committed axiom audits list all 109. Native tests pass **19,348
comparisons, zero mismatches**: 10,800 loaded actions/memos, 4,563 framing,
25 borrowed marker/order, 480 mapped action-option, 2,432 dropped-file,
432 span, 40 append-certificate and 576 complete report comparisons.

Only three old files activate the optimizations: an import in `ReplanPreparedU`,
an import in `UntouchedPlan`, and the projection import/call in the already
trusted `Mochid.rowsFoot` shell. No old pure definition body is rewritten and
no new trusted entry is added.

All combined head-1313 gates pass: native/default builds; 8,760 old written
statements and 173 Spec definitions unchanged (`meaning_exact: true`); 109
standard-axiom audits; `no_sorry_text 0`; TCB/board checks; four normal, four hot
and two mapped integration suites. Six inherited CkptClone meaning diagnostics
against the historical 1180 baseline retain unchanged statements and
`meaning_exact: true`; they are not own source edits. Fresh refreshes to 1318 and 1322 used full workspace backups; all edited
paths were checked against the backup. The only overlapping file, `Mochid.lean`,
retains both this flags projection and P3's new mapped API import/call.

The final head-1322 native/default rebuild passes. Its frozen daemon is
`efa22df70e7e749f15f2333b74f22d4a743950c7fe4e1afe742919a73c704cdb`.
A further ordinary loaded Cove-1,223 replay completes cleanly under 3,222 MiB
at **2,986,224 KiB = 2.848 GiB** sampled child-private memory, with all reply,
objects and log bytes still literally equal to the old matched control. Parent
RSS HWM is 6,430,428 KiB; child RSS HWM is 6,135,564 KiB. Planning is 48.655 s
and full RPC 73.592 s on the shared host; this is resource validation, not a
throughput claim. All final head-1322 gates pass: native/default builds, unchanged old statements
and Spec definitions, 109 standard-axiom audits, `no_sorry_text 0`, TCB/board,
four normal, four hot and two mapped integration suites. This follow-up is
published from `s4-land-memory-loaded` as `codex-s4p2`, with intent
“Reduce large landing memory with shared compact reports and borrowed history”.

Reproduction: [loaded controls](../tools/diag/c27-land-memory/README.md) and
[raw total-file replay tools](../tools/diag/c27-land-memory-native/README.md).
Compact results/hashes: [evidence](C27-R-land-memory-evidence.json).
Raw local requests, traces, copies and process samples: `.worker/c27-land-memory/`.

## Earlier loaded reduction (1215)

1215 retains the already-built post-snapshot state instead of replaying append
bytes repeatedly. Its twelve standard-axiom lemmas and 3,600 native comparisons
preserve the old actions/cache, including callback fallbacks. Its production-1180
controls add 100/500/1,223/3,000 files while keeping 2,432 original files: those
counts differ from the **total** workspace counts above. Isolated child-private
GiB before→after were 1.394→1.393, 1.844→1.804, 3.149→2.604 and 6.701→4.467,
with all replies/objects/logs literally equal. The fresh-1209 strict
1,223-new/3,655-total import passed at 2.603 GiB. The old Cove strict failures
remain in the legacy evidence; the subsequent 67-lemma loaded follow-up above
now makes the real-source total-file Cove target pass as well.

## Source landing and dependency recheck

The source landed as **1342**, without file conflicts, and workspace status
was clean. Its stale flag names gates's 1327 and itemsc's 1335. After a
transient HTTP 502 during the restart, refresh succeeded at head **1343**,
which includes both. Each attempt used a complete workspace backup; all
18 implementation files remain bit-identical and there are no source conflicts.

The merged native/default rebuild passes. Its frozen daemon is
`949cadc1825f39cd4161350d22cf80de7920aa89e5d9f7c2da8721c29b854b15`
at `.worker/c27-land-memory/bin/mochid.combined1343`. A further 1,223-file Cove
ordinary HTTP replay is clean under the unchanged 3,222 MiB cap, at
**2,992,088 KiB = 2.853 GiB** sampled child-private memory, about 300 MiB below
the cap. Complete reply, objects and log still compare literally equal with
the old matched control. Child RSS HWM is 6,157,804 KiB, parent RSS HWM
6,448,348 KiB. Planning takes 29.471 s and the RPC 49.078 s on the shared host;
these timings are resource validation, not a throughput promise.

All merged head-1343 gates pass: native/default builds, unchanged old
statements and Spec definitions, 109 standard-axiom audits, `no_sorry_text 0`,
TCB/board, four normal, four hot and two mapped integration suites. L1342 is
rechecked from this refreshed base; the resolution includes the test-only log
interface adaptation below.

The incoming local/remote log-parity change also makes plain local `log`
compact and limits its default output to 20 rows. The crash harness had assumed
unlimited `change ID ...` lines and therefore falsely reported its first
acknowledgement missing. A preserved 25-change store confirms that both old and
new CLIs have all IDs; the new CLI returns them with explicit `-n 25`. The test
now requests N+1 rows, recognizes every row in either known format, and checks
all acknowledged IDs, the exact count and distinctness. Unknown rows still fail.
The complete 60-edit crash run passes with four kills, six quiet-point
comparisons, all acknowledgements present and none duplicated. No log
implementation or existing theorem is changed by this harness repair.

## Closure and final integration

L1342 is **closed by 1350** (`open=false`, `open_by=[]` in the authoritative
conflict reply). The attempted local resolution was refused without committing
a change. A subsequent query confirmed the closure by 1350. Upstream **1345**
(`codex-s4p3`) independently fixes the crash harness by reading the complete
JSON log and checking landed IDs/count/distinctness. The duplicate local text
parser patch was discarded; no duplicate test implementation is published.

After another full backup, refresh to **1351** retained every evidence edit,
all 17 pure implementation/import files and the `Mochid` report projection.
The merged native/default build and all 109 standard-axiom audits pass. The
upstream JSON crash suite also passes. Full normal/hot/mapped integration
gates and the most recent strict memory replay are recorded on 1343 above;
no implementation module changed in this metadata integration.
