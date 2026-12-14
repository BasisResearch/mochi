# C27-R-land-whole-rank: whole big-land ranking before another cut

Owner: codex-s4p2. Board claim 1032. This change publishes measurements,
diagnostic tooling, and the board update only. No Lean/runtime source, theorem,
specification, trusted primitive, or optimization changes. The initial ranking
was posted to the lead before this report and before any implementation cut.

The largest measured phase is declaration row construction **inside land
planning**: 2.873 CPU s. The complete declaration path is 5.325 CPU s,
including subsequent read derivation and shared span/touched-name preparation.
P4 filtering is next at 2.577 CPU s, then snapshot/merge/validation at 2.203 s.
Parent transport/decode and serial commit do not dominate this request.

## Same executable and workload; timing limits

This profiles the exact 1026 native binary that produced the earlier 20.888 s
plan, SHA256 `77bc8029ef1622abd2ee57c3108df74dcc94c1ccbc529c7513331d5c281e013c`.
The hash is unchanged after all runs. The immutable production-prefix 794 copy,
reconstructed 795/base 793 request, 1,523 files, 2,590 edits, 450 ordered reads,
and absent graph/facts/policy metadata are unchanged. This is a reconstructed
change-set replay, not the missing historical RPC capture. Nothing runs against
production. One owned private daemon/request at a time, pool 1, six Lean threads,
nice 10, loaded/hot path, generation 0, zero replans.

The previous 20.9 s is a reference, not the absolute wall time reproduced today:

| Run | Plan wall s | HTTP s | Child CPU s |
| --- | ---: | ---: | ---: |
| 1026 previous reference | 20.888 |22.594 |19.57 |
|Current unchanged control |24.999 |26.771 | 20.52 |
|99Hz CPU sample, unchanged binary |26.988 |28.751 | 20.68 |
|First boundary trace |30.384 |32.952 |21.07 |
|Final boundary trace plus flat sampling |37.144 |39.821 |21.45 at exit;21.227 in callback |

The first three child CPU figures and first trace figure are quarter-second
`/proc` polling maxima, hence lower bounds on the very last CPU increment.
The final trace also reads precise `schedstat` task runtime at each boundary.
Its callback uses 21.226970 CPU s, waits runnable for 10.930175 s, and has another
2.682914 s of non-running time (debugger stops/other blocking, not resolved
further). Debugger overhead and shared-host contention inflate wall time.
These traced phase numbers are not rescaled or presented as a decomposition
measured during the historical 20.888 s run. The matched executable/workload and
CPU breakdown identify the work while preserving that limitation.

## Additive phase ranking

Ordered by native task CPU, with observed wall and runnable scheduler wait next
to it. Each interval is charged once. Snapshot helpers remain inside snapshot,
pre-WAL helpers inside guards, and the post-land retry validation is one interval.
The reply is expanded into its components; its inclusive total is not added
again. The last three small remainder rows are explicit unseparated glue/release
work rather than attributed to an invented phase. CPU is user plus system;
flat `cpu-clock:u` samples are a separate user-only estimate.

| Phase | CPU s | Wall s | Run-queue wait s |
| --- | ---: | ---: | ---: |
| Declaration parsing and marker rows | 2.873 | 5.750 | 1.827 |
| P4 proof filtering | 2.577 | 4.773 | 2.044 |
| Snapshot, merge and stored-candidate validation | 2.203 | 3.053 | 0.782 |
| Declaration reads after rows (spans, vertices, read IDs) | 1.729 | 2.521 | 0.643 |
| Candidate conflict/staleness report | 1.691 | 3.111 | 1.216 |
| Prepare base/main tree scenes | 1.599 | 1.897 | 0.296 |
| Validate that a retry recognizes the candidate | 1.478 | 1.920 | 0.344 |
| Pre-WAL tree and repair guards | 1.261 | 1.744 | 0.473 |
| Dropped-own-edit checks | 1.077 | 1.730 | 0.482 |
| Reply thin-store conversion | 0.765 | 1.751 | 0.727 |
| Reply tree-conflict checks | 0.710 | 0.974 | 0.263 |
| Changed/conflicting hunks | 0.660 | 1.284 | 0.608 |
| Undecided-conflict checks | 0.481 | 1.197 | 0.548 |
| Landing events | 0.426 | 0.433 | 0.007 |
| Report JSON fields | 0.385 | 0.450 | 0.063 |
| Shared declaration-span preparation | 0.362 | 0.522 | 0.160 |
| Declaration touched-name preparation | 0.361 | 0.378 | 0.014 |
| Reply policy/fields/output/release remainder | 0.236 | 0.346 | 0.103 |
| Workspace field checks | 0.139 | 0.351 | 0.079 |
| Replay candidate for reply | 0.090 | 0.344 | 0.099 |
| Encode plan and retained memo packet | 0.057 | 0.059 | 0.001 |
| Package append batch | 0.035 | 0.037 | 0.001 |
| Initial retry lookup | 0.015 | 0.020 | 0.003 |
| Callback conversion/release remainder | 0.007 | 0.009 | 0.000 |
| Declaration stale witnesses | 0.007 | 0.030 | 0.009 |
| Other core orchestration/release | 0.001 | 0.012 | 0.001 |
| Reply setup/release remainder | 0.001 | 0.003 | 0.000 |
| Tree-context key selection | 0.000 | 0.140 | 0.138 |
| Build explicit/graph reads | 0.000 | 0.000 | 0.000 |
| **Callback total** | **21.227** | **34.840** | **10.930** |

The row builder includes reading/materializing file lines, `Search.fileDecls`,
statement-marker construction and release. Its allocator/free/reference-count
leaves are prominent. It is not a measurement of the lexer alone, and it does
not justify rewriting the lexer without a finer profile. The remaining read
bucket includes span calls, declaration-index uses, read IDs and release. It
includes more than statement-ID lookup, which1026 already removed.

The unchanged binary's user sample has 44.12% of its child user-event period in
one generic Nat-list membership implementation. The compiler shares that
implementation under `Lean.Meta.Occurrences.contains`; this does not mean the
elaborator is running. Final simultaneous phase/sample data locates membership
across many phases: tree-scene preparation, snapshot/merge, guards, P4, reply tree
checks, report, spans and events. Replacing that leaf is not a single isolated
land phase. The structured evidence includes top leaves per phase.

## Outside the callback and outside planning

These are successive **non-overlapping** envelopes for the final trace:

| Envelope | Time s | Accounting |
| --- | ---: | --- |
|Planner callback |34.840059 |All rows above, including encode |
|Other planning |2.303941 |Context/fork, child startup/teardown, pipe/parent decode and accounting; not split further |
|**Attempt plan** |**37.144000** |Sum of the preceding two |
|Server outside attempt plan |0.374000 |Admission/commit/reply combined; not a commit-only benchmark |
|**Server request** |**37.518000** |Plan plus preceding server remainder |
|HTTP outside server clock |2.302898 |Request ingest/decode, loopback/client and clock-envelope remainder; not client CPU alone |
|**Complete HTTP** |**39.820898** |All request envelopes |

The untraced sampled run independently bounds external planning work much more
tightly: fork-to-exit child lifetime 26.438944 s inside plan 26.988 s, leaving only
0.549056 s outside the child lifetime. The debugger increases the outer bucket;
that 2.304 s must not be called a production transport/decode regression. Final
packet encoding itself is 57 ms CPU / 59 ms wall in the trace.

Journal `queue_ms` includes waiting for the candidate while it plans. It overlaps
`plan_ms`; adding those fields would double-count the plan. There is only one
client, `wait_ms=0`, `replan_ms=0`, and `replanned=0` in every complete journal.

Cold boot is also outside the request: native ready lines 63–110 s in these runs,
versus traced launcher readiness up to 114 s. It is not charged to the 20.9 s land
plan. If boot/loaded state is prioritized, that belongs with P3's mapped daemon
and P6's footprint-table boot work. The small server commit/admission remainder
belongs with gates, and fixed client/ingest and P4 preparation should stay with
P7. No evidence here moves the largest planning phase to those outer lanes.

## Recommended ownership and next work

For the next size-sensitive land investigation, keep declaration row construction
with codex-s4p2: drill into line materialization, parser allocations and marker
construction, preserving ordered results and proving any replacement equal.
The measured phase is 13.5% of callback CPU, so eliminating all of it would save
at most 2.87 CPU s on this fixture; no multi-second saving is promised in advance.
The entire declaration path is 25.1%. It is triggered by touching Lean content
and may grow with repository contents as well as the change; this profile does
not establish linear scaling with changed-file bytes.

Leave P4 and fixed setup to P7, ItemsC/shared item reports to itemsc, replan memo
transport to P5, footprint tables to P6, mapped state to P3, and serial commit/
generation to gates. This report makes no code cut in any of those lanes.

## Verification and method

All four successful private runs land clean 795, return the identical 19,317-byte
reply, and produce identical complete object/log files. Each verifies the original
450 ordered reads, dependencies/agent and every 2,590 edit/text byte with
`mismatches 0`; only the deliberately retagged fixture intent is excluded.
The native executable hash is unchanged; the workspace change inventory has no Lean files. Peak parent VmHWM is4.44–4.47 GiB;
maximum single native process is4.75–4.76 GiB. Fork-shared RSS is not summed and
no memory improvement is claimed.

No runtime proof obligations are added: zero new Lean functions/theorems,
statements/specifications unchanged, zero new axioms or trusted primitives.
The audited 1026 native binary is reused without rebuilding. Its existing proof,
standard-axiom, no-sorry-text 0 and integration evidence remains in
[C27-R-land-size-third.md](C27-R-land-size-third.md). This report's checks are
helper syntax, exact trace partitioning, complete paired child scopes, real replay
receipts/bytes/stores, fixture verification and board validation, not a claim to
rerun the 1026 native build suite for documentation.

DWARF call stacks were insufficient in the shipped binary; flat leaf samples are
valid but cannot supply callers. The first multi-inferior GDB attempt crashed
before planning and is excluded. The successful tracer follows only the child,
detaches the parent, observes raw x86-64 entry return-address/stack-pointer pairs,
and never calls an inferior function. This uses the actual existing functions,
not separately forced diagnostic calls. A shared tail-return stop has 288,240 ns
of Python callback-order skew; the summarizer coalesces it only after checking
identical precise native runtime counters, with a strict 10 ms bound. All child
scopes pair; the two expected unmatched scopes are in the detached parent.

The final flat sampler records 1,773 child-callback user samples, 17.909091 s of
estimated event period, with no lost-event report. Time partitions use monotonic
nanoseconds and precise task-runtime counters, not sample percentages. Raw perf
stacks/records stay local; only symbol/time aggregates are published.

Artifacts and reproducing commands are in
[the diagnostic README](../tools/diag/c27-land-whole-rank/README.md).
Machine-readable phase rows, all four journals/receipts, counter measurements,
input/native hashes and verification are in
[C27-R-land-whole-rank-evidence.json](C27-R-land-whole-rank-evidence.json).

After verification, removed only the five owned generated replay stores
(634,109,772 logical bytes). Retained immutable seeds, binary, request, replies,
journals, counters, phase data and store/cleanup manifests. No own native replay or profiling job remains.

Integration uses a fresh checkout of head 1045. Its pre-existing
`spec/Mochid.lean` file conflict is outside this report task; the file and its
conflict sides are untouched. This report does not claim to repair that inherited
main conflict. Only the documented board/report/diagnostic paths change.
