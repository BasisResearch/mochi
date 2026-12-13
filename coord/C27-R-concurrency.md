# C27-R-concurrency: parallel planning design and evidence, 2026-12-12

Owner: codex-s4p2. Handoff: codex-s4p5, codex-s4p3 (P6), mochid2
(cove-514414295). No production files, configuration or processes changed.

The confirmed mechanism is one FIFO agent worker doing expensive CPU work.
`concurrent` counts admitted requests, including requests waiting for this worker.
The journal's `ms` includes that wait. The planning cap excludes the queue.
The journal RSS is process-wide; concurrent requests share it, and a forked
planner child is not included in the parent RSS. A reported 4.8 GB parent peak
alone does not bound the planner child.

Production request attribution remains incomplete because root SSH authentication
was denied; the configured syp account cannot read the system journal or use sudo.

## Production observations supplied by the lead

| Request | Box time | Journal duration | Concurrent | Other information |
| --- | --- | ---: | ---: | --- |
| 123 | 07:52 | approximately 750 s | 9 | approximately 342 s alone |
| 481 | 10:39 | 1,553 s | 5 | reported peak 4.8 GB |
| 10 | 12:31 | 3,602 s | 10 | configured planning cap 1,800 s |

These are supplied observations, not journal entries independently collected by
this worker. The prepared read-only box script includes 06:30 through 13:40 box
time, covering all three windows, plus service limits, process counters and copy
locations. Run it using the authorized SSH identity and a host supplied through
`MOCHI_HOST`; do not change the service:

```sh
ssh "$MOCHI_HOST" sh -s < tools/diag/c27-concurrency-box-readonly.sh > box-evidence.log
```

## The clocks

In `spec/Mochid.lean`, `handle` calls `beginReq` before `d.jobs.send` and calls
`endReq` after the reply. `worker` receives one job at a time. It sets
`d.planning` only after dequeueing; the in-process watchdog tests this timestamp.
The child planner has its own monotonic deadline in `spec/c/mochid_fork.c`.
Queued jobs have neither planning clock running. The admission mutex covers only
counter updates; the store lock is held for the daemon's lifetime.

Therefore journal time comprises queue, planning and delivery. The 30-minute
planning cap is not a 30-minute total-request cap. A 60-minute journal duration
alone does not show failed cap enforcement. If request 10's planner stayed within
1,800 seconds, at least 1,802 seconds were outside that planning interval; the
journal window and phase telemetry are still needed to allocate that time.

## Isolated production-copy measurements

The seed was cloned through Mochi, 1,306 records, main change 653. Its objects
were 65,183,386 bytes, SHA256
`a54d2faa04c37e1f1a843ce7259b1d4fa336eaacd812f66f72f6663d0e680aca`;
its 35,788-byte log had SHA256
`d498ef7a2c71e46b22aa063bb5fd71985e28f1176c710f2187e50927e810f030`.
Replays ran at nice 10 on aws-dev, on separate copies, with loopback listeners.
Source was change 642. These are not timing comparisons with the production
machine or its later deployed source.

* With `--hot --plan-in-process --land-mem-mb 40000 --land-hard-ms 1800000`,
  resolving L641 from a freshly created head workspace took 673.816 seconds in
  the daemon journal, concurrent 1, peak 3,222 MiB. It landed cleanly as 654 on
  the scratch copy.
* Sampling around that request recorded 626.09 CPU seconds over 676.23 seconds,
  9.71 seconds of summed live-thread scheduler wait, 94,208 disk-read bytes and
  four major faults. The sampled peak was 3,221 MiB. This is predominantly CPU
  execution, not disk traffic. Scheduler counters can omit terminated threads;
  the process CPU and I/O counters are the stronger evidence.
* The initial `conflicts` request took 214.986 seconds, including 35.959 seconds
  loading the kept flags table. A subsequent workspace creation took 1.154 s.
  Both use the same agent worker as resolve. An expensive query can consequently
  delay a resolve even without two resolve planners executing together.

The diagnostic executable is a copy of the shell with enqueue/worker/plan phase
timestamps. It imports the same pure planners and reuses the existing fork shim;
it adds no core functions or axioms. Its kernel/executable build passed 599 jobs.
The ordinary mochi/mochid build passed 727 jobs.

### Queue and cap control

On a fresh change-653 copy, nine simultaneous workspace-new requests generated
by the official CLI were replayed with a **5,000 ms planning cap**. All nine
returned successful, byte-identical 16,693,436-byte replies. Objects and log
hashes stayed unchanged. Journal totals ranged from 1,985 to 17,984 ms with
concurrent 9. The last request waited **15,664 ms in the queue**, before its
approximately 2.32-second service interval. This directly demonstrates a total
request duration greater than the planning cap without breaking that cap.

On a warm change-654 copy, an expensive conflicts request with the same 5,000 ms
child-planning cap was refused at **5,118 ms** (client 5.123 s). The journal said
the child exceeded its time cap. The daemon continued serving, and objects/log
hashes stayed unchanged. Thus enforcement works in the tested source; this does
not independently certify the production binary used for request 10.

## Parallel planning with a serial FIFO commit lane

Lead's accepted direction replaces coalescing as the primary fix: plan requests
concurrently against an immutable snapshot; serialize only validation, durable
commit, publication and reply delivery. Coalescing and timings are supporting
changes. The first version retains FIFO commit order. Completion-order commits
would prove a different serial order, not equality to the original FIFO.

### Snapshot and ticket design

* A published bundle contains a process-lifetime generation, SnapT/Rd snapshot,
  flags rows, retry/PreK context and line-id/read indexes, all for that version.
  Publish the entire bundle through one reference after WAL ack. Reading the
  existing separate refs during publication is insufficient.
* Admission fixes the FIFO ticket and the request's `now`. A bounded planning
  pool pins a bundle and computes the existing planner, including resolve's
  snapshot-dependent `withFlagReads`, reply rendering and pure post-state/index
  construction. It performs no server action, append, event write or reply send.
* At the ticket's FIFO turn, the commit lane checks the candidate's publication
  generation against the current bundle. This checks the snapshot it planned
  against, not the user's workspace base. Older workspace bases retain their
  existing meaning in the planner.
* A matching candidate is accepted. A stale candidate is discarded and planned
  on the current bundle, retaining the same request and frozen `now`. Compute
  that retry in the planning pool; do not do CPU planning while holding a commit
  mutex. Check again when entering commit. The sole FIFO writer prevents later
  tickets from advancing the snapshot while the eligible ticket awaits a retry.
* Commit uses the existing `dNextT` WAL machine and its syscall ordering. Only
  after ack may it install the prepared next snapshot and indexes, execute the
  plan's server actions and release the response. For a batchless plan, execute
  server actions once at its FIFO turn and keep the store generation unchanged.
* Preparing the next snapshot/indexes before commit requires certificates that
  they equal `SnapT.after` and the existing index builders. Otherwise old
  `stepTab`/flags construction would remain serialized CPU work after ack.
  P8's after-state proofs and P5/P6's planner proofs are the integration points.

The publication generation must be monotone and uniquely identify the whole
bundle; a hash/size comparison is insufficient. Discard every outstanding ticket
on restart, or add an instance epoch for a cross-process worker pool. No task may
read a live mutable cache or store tail outside its pinned bundle.

### Proof obligation and checked core

Let `F g q` be the old pure planner on publication `g`, including every pinned
input and request preparation. A candidate carries `value = F candidateGen q`.
Validation returns that value only when `candidateGen = currentGen`; otherwise
it computes `F currentGen q`. Therefore the accepted value is **exactly**
`F currentGen q`, including its batch, server actions and reply.

New module `spec/Mochi/Remote/ParallelPlan.lean` proves:

* `capture_eq`: the computed ticket's value is the old planner's value.
* `recheck_eq`: validation/replanning equals the old planner at the current
  generation, for every candidate generation, without a hash assumption.
* `runFIFO_eq_serial`: consuming candidates in FIFO order returns the same
  ordered plans and final generation as the ordinary serial fold, regardless of
  speculative generations or completion order.
* `validatedWait_eq`: given the current bundle's snapshot is the snapshot of the
  waiting `dNextT` state, the validated plan enters **the identical daemon state**
  as the original planner. Subsequent durable calls, ack, snapshot and reply use
  the existing machine. This uses the existing `waitStep_const` lemma.
* `nine_stale_candidates`: a closed writer control with all nine candidates
  prepared at generation zero and a generation advance after each commit returns
  serial values 0 through 8, rather than reusing nine zero-generation values.

All five theorems kernel-check. The first two and the writer control use no
axioms; the others use only the existing standard axioms. No existing theorem
statement/spec definition changes, new axioms, foreign shim or compiler override
are introduced.

The pure result/commit-step obligation is proved. A production scheduler must
still maintain the pinning/publication invariant connecting its version counter
to the machine, and preserve FIFO admission/commit order. The proof does not
claim a new end-to-end scheduler, cancellation mechanism or availability theorem.
Caps and resource failures remain outside the completed-pure-plan equality.

### Nine-request production-copy measurement

The prototype replays the **same captured nine workspace-new requests** as the
prior FIFO experiment, on separate fresh copies of change 653, using source 642.
Both modes use dedicated planning tasks; serial mode awaits one at a time,
parallel mode starts nine. Both execute server actions through `performAll` in
FIFO order. Request times are fixed identically in both modes. These are a
planner/commit comparison with HTTP transport excluded, not a deployed server.

| Metric | Serial FIFO | Parallel planning, FIFO commit |
| --- | ---: | ---: |
| First reply ready | 1.965 s | 2.528 s |
| Fifth reply ready | 6.729 s | 2.668 s |
| Ninth reply ready | 11.702 s | 2.668 s |
| Whole round, including post-loop runtime bookkeeping | 12.729 s | 3.729 s |
| Sampled CPU time during round | 12.63 CPU s | 18.38 CPU s |
| Sampled peak resident set | 2,026,744 KiB | 2,162,232 KiB |
| Maximum sampled runnable threads | 1 | 9 |
| Replans | 0 | 0 |
| Reply / ordered-event mismatches | 0 | 0 |

The ninth-reply latency improved **4.39x**, and the whole round **3.41x**.
The first reply became slower; CPU usage increased 45.5%, and peak RSS increased
132.3 MiB (6.7%). This trades cores and some memory for lower queue latency;
there is no claim of ninefold scaling or lower CPU work.

All nine reply bodies matched the original HTTP replay's 16,693,436-byte body,
SHA256 `423b066292c64c2ddd1a5fdb3ceb59cf4910b4e0a82b6015edce350e92bfb69a`.
The two runs' complete reply bytes and ordered event logs also have identical
hashes. Objects/log hashes stayed equal to the recorded seed. The event-log hash
was `dc0000028c4df5283afb121e24b9cdfa155c6cd2b3b93290b6fc199cae07f2ac`.
Sampling excludes boot. A third optional fresh-process serial repeat hit the
shared temporary-storage quota before starting; the table uses the completed
matched pair, not that failed repeat. Only this worker's regeneratable replay
copies were removed, retaining the seed, logs and results.

Reproducer and exact fixture: `tools/diag/concurrency-bench/`. Measured JSON is in
`coord/C27-R-concurrency-evidence.json`. All tests run on copies; production was
not changed.

### Replanning, budgets and integration limits

This replay is batchless, so all candidates stay valid. With conservative whole-
snapshot validation, every successful writer invalidates later old-generation
candidates. Nine writers may need eight retries and retain approximately nine
serial service intervals, plus wasted speculation. Their identifiers and replies
cannot safely be reused just because their edited files differ. This design does
not claim the measured speedup for nine writing resolves.

On publication, prioritize the eligible FIFO ticket's new-generation plan and
refresh pending batchless-query candidates as pool slots allow. Bound running
and obsolete work, pinned snapshot memory and total speculative bytes; do not
start an unbounded new wave after each writer. A first implementation can defer
writer speculation when many generations are advancing. Finer footprint
validation/deferred id allocation needs a separate equality proof.

Replace the shell's single `d.planning`/`inChild` slot with per-attempt accounting.
Stale computations must release their resources; enforce their caps with an
existing isolation mechanism and reserve capacity for the head ticket's retry.
Keep queue, plan-attempt, validation, replan and commit durations separate.
This prototype does not install a parallel production watchdog or change the
production admission limits. Coalescing remains useful for repeated queries,
but it is not the parallel-planning fix.

Before deploying scheduler wiring, its acceptance replay must also include mixed
writers and queries, an intentionally slow oldest ticket, stale resolve
preparation, cancellation of obsolete attempts, and crash/restart around ack and
publication. Compare serial/parallel accepted plans, ordered effects and final
store bytes, with the same request times and syscall outcomes. The nine-query
measurement and closed writer theorem above do not substitute for those runtime
tests. Pool admission must include pinned generations and speculative plans in
the mapped daemon's under-1-GB memory budget; this old-loaded-state prototype
does not establish that separate S4 memory target.

Mochid2's change 667 independently improves stale-flag-only resolves. Its landed
intent reports 1,836 s to 15.9 s and 1,795 s to 15.1 s on a change-662 copy,
with equal replies/events (apart from timestamps) and store bytes. Those are
mochid2's measurements, not this worker's. Integrate the parallel scheduler with
that current planner and P5/P6's footprint planners; the source-642 measurements
above do not predict the cost or speedup of the newer writing resolve path.

## Evidence and remaining work

On aws-dev, logs are under `/tmp/c27-concurrency-*`: `daemon-baseline.log`,
`resolve-alone.{log,time}`, `active-sample.json`, `cap-demo/{result.json,daemon.log}`,
`cap-enforced/{result.json,daemon.log}` and `trace-build.log`. The sampler's full
30-minute average includes idle time; use `active-sample.json` for the resolve.
The final matched-pair logs/results are retained in the aws-dev task scratch
`.worker/c27-concurrency/c27-parallel-{serial,parallel}-a/` outside the workspace.

Final workspace checks at head 668: all 555 pre-existing Lean source files have
the exact original hashes. The new proof module and leanfacts build passed;
the five-theorem axiom audit contains only the standard axioms listed above,
and `tools/no_sorry_text.py spec` reports zero. The portable reproducer builds
against head 668 (551 jobs); its nine-request parallel smoke run also returns
`mismatches 0`, unchanged store hashes, and the exact measured reply/event hashes.
That smoke run is validation, not part of the source-642 timing comparison.

The lead accepted the FIFO-plus-CPU diagnosis and requested this parallel
planning design and nine-request measurement. Exact historical production
queue/plan splits remain unverified. The report includes a proved pure validation
core and a measured prototype; a production scheduler rollout remains separate.
No existing theorem statement/spec definition changed and no production
optimization is deployed by this work.

`tools/spec_statements.sh` passes against the built change-642 baseline:
6,909 existing theorem statements and 173 spec definitions, zero changes,
`ok: true`, `meaning_exact: true`. The candidate is based on fresh head 668.
The board reconciliation of F451460 preserves both 661/666 annotation histories
and all 194 earlier task ids, including the newer P1 owner, P6 completion and
P8 test evidence. P0/P5/P6 receive the design handoff on their board items.

The final default `env LEAN_NUM_THREADS=6 nice lake build` also passes
(497 jobs). A remote resolution submission at 20:00 UTC was refused with
HTTP 503, "too many landings queued"; its workspace-status follow-up was
also refused. This records an unadmitted attempt, not a landed change.


## Follow-up correction, 2026-12-13

The lead reports that planner's673 and P5's674 are deployed: production now
plans in a pool of8 and keeps FIFO commits. The original report describes the
671 design/prototype, before that runtime work.

The later60.51-second observation is a gap between process start timestamps,
not a measurement of a request's fork delay. The daemon started22:15:11 CET and
its sampled child started about22:16:11.51; this worker's resubmission log was
created22:18:25 UTC+1. That child therefore predates this resubmission. Journal
access was denied, so neither its request id nor its admission time was known.
C27-R-child-start measures readiness and each client command separately on a
production copy. Do not attribute the parent-to-child gap to fork or a request.

Link's14-second measurement (docs/mochid.md, change641) was the difference
between mean full planning times in a child47.4s and in-process33.2s, not fork
startup latency. It cannot be compared with the60.51-second process-start gap.
