# C27-R-writelane: a ready batchless write need not wait for a slow head

Owner: gates, taken over from planner (who stays on refresh speed). Follows
C27-R-planlane (673, the lane) and C27-R-readlane (684, reads out of the order).
Production was never touched: every measurement is on a copy of its store.

## What was wrong

673 turns the queue's planning cost from a sum into a max, and 684 took the requests
that change nothing — `conflicts`, `obligations`, `status` — out of the commit order
altogether. Every remaining request still commits in admission order, so one slow
request at the head holds up everything behind it even when their plans are finished
and waiting. C27-R-planlane says so in as many words: "it does not fix head-of-line
blocking".

Production, as the lead reported it: a refresh planned for 677 s, and a land and a
resolve whose own plans took 297 s and 40 s waited 664 s and 568 s behind it. Earlier
the same day, new workspaces waited **1,248-1,690 s for 3-7 s of work**.

## Two things that bound what this item can do

**Two appending writes can never commute in Mochi.** The store is an append-only log:
commit A then B and the two changes carry swapped ids against B then A, so the states
differ. `WriteLane.appending_writes_do_not_commute` is that as a closed control. So
no footprint test can license reordering lands or resolves, whatever their footprints
say, and the land-behind-a-refresh half of the incident is **not** fixable here. It
belongs to refresh speed (P4) and the slow-resolve work (P5/P6).

**The lane cannot test the requests it bypasses.** The exact condition
(`WriteLane.writeEarly_noAdvance`) asks that every *earlier* pending request append
nothing — but those are precisely the ones whose plans have not finished, which is
why the lane is blocked on them. So the test must be one-sided.

## What is proved

`spec/Mochi/Remote/WriteLane.lean` imports 671's `ParallelPlan` through 684's
`ReadLane` and changes nothing in either; `gen`/`vals` are `ReadLane`'s, tied to
`ParallelPlan.runFIFO_eq_serial` by `ReadLane.serial_eq`, so these theorems are about
the same serial order 671's are.

* `Commutes old advance a b` — running `a` first does not change `b`'s answer, running
  `b` first does not change `a`'s, and either order leaves the same generation.
* `writeEarly_eq` — if `r` commutes with every earlier still-pending write, committing
  `r` ahead of them gives the serial FIFO's final generation and an answer list that
  is the serial FIFO's with `r`'s own entry moved to the front and **no other change**.
* `old_after_commute` — a commuting write's answer *is* its serial answer. This is
  strictly stronger than the read lane, where a read is answered at the generation it
  read.
* `commutes_of_readOnly` — two requests that append nothing always commute, with no
  further hypothesis. **No axioms.**
* `writeEarly_noAdvance` — the exact case: candidate and all earlier pending requests
  batchless, so even the early answer is exact.
* `batchless_early_harmless` — **what the lane relies on.** A batchless candidate
  committed early leaves the generation where it was and gives every other request
  exactly its serial FIFO answer.
* `FpDisjoint` (Bernstein's conditions) and `commutesOn_of_disjoint` — the footprint
  bridge. Worth knowing where each hypothesis lands: footprint determinism (`det`,
  which is what `Foot.PartSound` says about the daemon's planner) and write locality
  (`loc`) **discharge `ansR` and `ansW` on their own, with no axioms**; only `genEq`
  needs the store-level `swap`, and `swap` is the hypothesis that is false for
  appending writes. Kept for the day the store grows an update that does commute.
* Controls: `commuting_writes_need_not_wait`,
  `non_commuting_writes_may_not_be_reordered`, `appending_writes_do_not_commute`.

Axioms: `propext` for six, and `commutes_of_readOnly`, `commutesOn_of_disjoint`,
`commutes_of_commutesOn`, `FpDisjoint.symm`, `old_after_commute`,
`vals_after_commute`, `gen_after_commute` and all three controls depend on **none**.
No new axiom, no `sorry`, no `native_decide`, and no statement of 671's or 684's moved.

## The weakening, and that it was accepted

A batchless write brought forward is answered on the generation it was **admitted**
on rather than on the generation of its turn, and its audit event takes its place in
the event log at the commit rather than at the admission — so 671's ordered event log
records the commit order. Nothing any other request sees changes; that is
`batchless_early_harmless`.

**The lead accepted this on 2026-12-13, as the same weakening accepted for the read
lane in change 684**, and is telling Kiran. `--no-write-lane` restores 673's strict
admission order, and the "ready on" line says which of the two is in force.

## What changed in the shell

`spec/Mochid.lean`, the lane functions only (planner owns the refresh and
`changedPaths` code in the same file and is changing it for C27-R-refreshcost):

* `Cand.appendsNothing` — `.ws` is batchless by construction (`workspace new` emits
  its audit event and its bytes, no batch); `.plan _ _ p` is batchless when
  `p.batch.isNone`. A capped or unplanned candidate is never brought forward.
* `drainJobs` takes everything the channel can give right now
  (`Std.CloseableChannel.tryRecv`, non-blocking); `firstReadyBatchless` finds the
  first held job whose plan is finished (`IO.Promise.isResolved`, so readiness is
  tested without blocking on it) and appends nothing.
* `nextJob` is the whole change: FIFO, except that when the head's plan is **not**
  finished, the first later candidate that is ready and batchless commits first. The
  head and the rest stay in order behind it.
* `worker` gained a `pend : List Job` parameter, threaded through its recursive calls.
* `Daemon.writeLane`, set from `--no-write-lane`, and printed on the "ready on" line.

Why this invalidates nothing: a batchless plan does not advance the generation —
`.deliver` calls `publishPub` only `if p.batch.isSome`, and C27-R-concurrency states
the same rule — so the installed bundle still describes the state and every candidate
already planned on it stays valid. Nothing is replanned.

A candidate carrying a batch is never brought forward, which is the append-only-log
finding above.

## Reproduced

`tools/diag/c27-writelane/replay-writelane.sh` is the fixture: on a production copy,
a real `mochi refresh` of a workspace with an edit (slow, and it takes the commit
lane) and then three captured `workspace new` requests 0.3 s later, with
`--land-hard-ms 60000` so the round costs a minute instead of twenty. Numbers are in
the board item C27-R-writelane.
