# Cold local refresh and resolve: full-clone follow-up

Owner codex-s4p2, board C27-R-local-rr-readers. The earlier23-equality component
landed clean as1735. L1708 was already resolved by P7 in1716; no new resolve is
needed. This follow-up integrates P7's1743 before publication.

The freshly fetched full clone was head1737, including1735:3474 records.
Refresh/resolve fixtures have3825/3826 files, a real uncommitted README edit
and a nonempty merged conflict result. Final source is main1743 plus this
patch. Each local run has no daemon and a fresh footprint. Ready loaded-daemon
boot is excluded; all daemons are stopped/reaped. Primary daemon references are
reused only because its native binary is byte-identical, with identical input
hashes. The prior-agent-history refresh has a separate matched daemon run.

| Command | Cold local wall / native peak | Ready daemon wall / sampled request peak | Ratio |
| --- | ---: | ---: | ---: |
| refresh | 42.67 s / 1.085 GiB | 36.45 s / 7.088 GiB | 1.171× |
| resolve | 47.90 s / 1.675 GiB | 40.12 s / 7.452 GiB | 1.194× |
| refresh with prior agent history | 81.51 s / 1.570 GiB | 49.19 s / 7.151 GiB | 1.657× |

All three measured shapes finish within2× their matched daemon and below2GiB.
Complete replies, objects/log, workspace bytes/modes and timestamp-normalized
events have zero mismatches.41 complete historical/root/file values match;
every Option flag row matches, including699/705. All persisted footprint files
are byte-identical to the control. Client/source hashes still match after gates.

The extra refresh uses our own agent name, codex-s4p2, which already has
landings in this same private history. This exercises the complete cold-flag
path that a newly named workspace skips. It preserves the same uncommitted edit
and produces the same complete reply as control and daemon.

At the initial head1737 baseline: resolve90.04s/1.772GiB vs40.76s daemon;
refresh51.33s/1.380GiB vs37.63s. The native ranking was P7 consumer54.47s
(base table11.44s nested), cold flags12.07s (rows2.44s nested), tables5.37s,
preparation4.90s and text index3.46s; scheduler wait0.14s. Nested terms overlap.
P2 took the largest independent term, cold flags, then reused P5's landed
dense snapshot producer. Before P7's1743 arrived, the adapter completed at
70.37s/1.800GiB resolve and41.68s/1.364GiB refresh, both full comparisons0.

P7's1743 supplies most of the later resolve improvement. At1743 without this
patch the same fixtures measured resolve48.81s and refresh43.89s; the agent
history refresh was84.57s. The final measurements above are authoritative.
These single paired differences are small and include shared-host/allocation
variation; they are not claimed as a precise speedup. The earlier isolated
flag phase12.2876→8.7629s belongs to the pre-P7 prototype, not this final build.

Final implementation:

- BoundedTasks.collect_jobs proves the six-job batch returns exactly the serial
  values, in order, using Lean's existing task pool. Each batch is fully joined,
  folded and released before the next. No history-by-files result matrix stays
  live. Compiler output confirms collection precedes the next recursive batch.
- ColdKeysTasks.joinMarked_eq, fold_map_eq, reference_append, collect_eq,
  cold_eq and cold_eq_tasks preserve every flag, failure and fold order. The
  mark/join uses one array pass. P7's ColdRowsAnc.rows is kept exactly; selected
  resolve flags and paired materialization remain P7's implementation.
- TreeQueryDenseLines.schedule_eq, line_eq, reader_eq and reader_eq_dense reuse
  P5's SnapshotDense/SnapshotJoinMemo lemmas. Only eight recent dependency
  schedules may stay cached; arbitrary IDs and invalid dense schedules retain
  the checked exact fallback. The bridge replaces SnapshotJoinMemo.reader,
  which P7's actual fileReader calls. TreeQueryFast preparation and tree-memory
  policy are untouched. Generated C confirms the actual adapter calls.

All11 equalities are unconditional and use only propext, Classical.choice and
Quot.sound. Existing load/Inv/Written/text-index/collision/conditional-Twin
contracts remain unchanged. The compact reader gains no Rd.Agrees claim.
No old statement or spec definition changed; no P7/Main body edited. The only
existing product edit is two imports in LocalRRQueries, plus three new pure
modules. No new assumptions, axioms, sorry, native_decide, own extern or
implemented_by. No daemon pool/default or protocol change; daemon binary unchanged.

Gates: native/default builds, all11 kernel checks, source audit, full flag rows,
41 snapshots, remote/retry/limits/daemon-crash/mapped-hot retry PASS;
no_sorry_text0; TCB94 entries/124 files; board PASS. Mandatory:
fuzz regressions: 18 passed, 1 still failing as expected, 0 failed. All tests/replays use private copies and both fleet
locks. No box changes or production Cove writes. Raw metrics, load samples,
input/output/binary hashes and earlier explicitly labelled experiments remain
in .worker/c27-local-rf-rs-p2 and the structured evidence beside this report.

The prior cleanup freed56.713GB from owned finished workspaces/replay stores;
receipts and the315MB source archive remain in cleanup-20261216. The requested
1676 cross-machine failures were already reported and published1677; they were
not rerun as part of this task.
