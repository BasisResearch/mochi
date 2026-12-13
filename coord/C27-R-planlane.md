# C27-R-planlane: mochid plans in parallel and commits in one FIFO lane

Owner: planner. Follows C27-R-concurrency (codex-s4p2, change 671), which proved the
obligation and measured a prototype but changed no daemon code. This item is the
daemon change. Production was never touched: no restart, no file change, no process
of it signalled. Every measurement is on a copy of its store.

## What was wrong

`spec/Mochid.lean` had one `worker` thread take one `Job` at a time off one channel
and do everything for it: the hot gate, the flags table, a resolve's `withFlagReads`,
the plan (in-process or in a forked child), then validation, the durable commit and
the reply. Planning is minutes of CPU, so with the admission limit of nine landing
requests (`Limits.lands`) the ninth waited for eight whole plans. `beginReq` runs
before `d.jobs.send`, so the journal's `ms` included that wait, but `d.planning` —
the clock the planning cap is measured against — started only after the dequeue. A
request could therefore take far longer than the cap without the cap being broken,
and nothing in the journal said how much of its time was queue.

## What changed, and what it rests on

`spec/Mochid.lean` is the only file touched. It is the unverified shell and is
already listed in `docs/TCB.md`, so the trusted base does not grow; nothing under
`spec/Mochi/` changes, so no theorem statement and no spec definition moves.

A request's plan is now computed when it is admitted, on an immutable published
bundle, while the tickets before it are still committing. The `worker` loop keeps
its FIFO order and does only validation, the commit, publication and the reply.

* `Pub` is the bundle: `gen`, the snapshot `S`, and the `rows`/`kept`/`tab` the
  serial worker used to read from `d.flags`/`d.kept`/`d.tab`. `publishPub` installs
  one through a single reference, only from the commit lane, only after the machine
  published its snapshot. `gen` counts installations.
* `attemptIn`/`attemptOn` is one planning attempt on a pinned bundle. It performs no
  server action, no append, no event write and no reply — planning only, so running
  it before its turn cannot be observed. It takes a slot of a bounded pool
  (`--plan-pool`, default 4) and a row in `d.attempts`, so the watchdog's caps apply
  to it.
* The old `planChild` is split: `planIn` brings the **plan** out of the child, and
  `stepWith` steps the machine with it. `stepWith` is `ParallelPlan.validatedWait`'s body
  with `recheck` already resolved to the validated plan, and it is justified by the
  same imported, proved lemma the old `planChild` used: `waitStep_const`.
* At a job's FIFO turn the lane tests two things, and plans again on the current
  bundle if either fails:
  1. the candidate's generation is the installed bundle's;
  2. that bundle's snapshot is the snapshot the machine state is waiting on,
     compared by log size.

Test 2 is the point worth reading twice. `ParallelPlan.validatedWait_eq` gives the
serial worker's exact daemon state **given** `planSnapT s = some (snapshots current)`.
671 left that as an invariant a production scheduler "must still maintain". Here it
is *checked* at every commit instead: the daemon's snapshots only grow (each is
`S0.after p`, `daemon_snaps`), so an equal log size identifies the same snapshot —
the same kind of witness `rixFor` already uses for a kept read index and `loadKept`
for a kept flags table. If a bundle ever failed to describe the waiting state, the
request would take the old serial path rather than a plan from the wrong snapshot.

What is proved, and where: `ParallelPlan.recheck_eq` (the accepted plan is the old
planner's plan on the current generation, for every candidate generation, with no
hash assumption), `runFIFO_eq_serial` (the whole ordered round equals the serial
fold, for any completion order), `validatedWait_eq` (the state entering commit is
the serial worker's), `capture_eq`, `nine_stale_candidates`. All five are 671's and
unchanged; this change adds no Lean theorem and no axiom.

What is **not** proved, stated plainly: the shell implements `recheck`'s test rather
than calling `ParallelPlan.recheck`. It cannot call it — a `Ticket old req` carries a
proof against one fixed `old`, and the shell's `old` comes out of an `IO.Ref`, so the
value read at capture and the value read at validation are different Lean terms. What
closes the gap is that both of `recheck`'s premises are now runtime tests (above),
and that `d.pub` has exactly one writer, the commit lane. Caps and resource failures
remain outside the equality, as in 671.

## Per-request accounting

`d.planning`/`d.inChild` described one attempt and could not describe several, so
they became `d.attempts`: id ↦ start, resident memory then, its job, and whether it
is in a child. The watchdog walks all of them. The journal line gained
`queue_ms plan_ms wait_ms replan_ms replanned`, and a new `attempt` line gives
`gate_ms rows_ms prep_ms plan_ms where=` — every step that used to sit between the
dequeue and the fork with nothing recording it.

## Limits and what still needs deciding

* A planning child is a `fork` of a multi-gigabyte process, so the pool, not
  `Limits.lands`, is what bounds planning memory. The most attempts at once is
  `pool + 1` (the head ticket's retry runs beside the pool).
* Nine *writing* requests can invalidate eight candidates and keep roughly the
  serial cost, plus the wasted speculation. 671 says this; nothing here changes it.
  The measured gain is for a round that does not advance the generation.
* `--plan-in-process` now has several attempts measuring memory growth against a
  shared parent RSS, so its per-attempt memory cap is conservative. Production plans
  in children, where each has its own `RLIMIT_AS`.

## What this fixes, and what it does not

Parallel planning turns the queue's **sum** into its **max**. Nine requests that each
cost one plan used to cost nine plans for the last of them; now they cost
`ceil(9/pool)` rounds. That is the measured production case: C27-R-concurrency
records 5-10 requests queued and 20-76 minute waits, with each plan minutes of CPU.

It does **not** fix head-of-line blocking. The commit lane is FIFO, deliberately:
671's `runFIFO_eq_serial` proves equality to the serial FIFO *because* the order is
kept, and "completion-order commits would prove a different serial order, not
equality to the original FIFO". So one pathological request at the head of the queue
still holds up everything behind it, even when their plans are already computed and
waiting. The two mixed replays below show both halves of this: with the expensive
request last, the eight others are answered while it plans; with it first, they wait
for it.

The next step for that, with its exact condition, so it is not confused with this
one: a candidate whose plan has `batch = none` **and** `server = []` writes nothing
and appends nothing, so answering it as soon as it is ready reorders nothing
observable. Its reply would then equal the serial FIFO's reply *at the generation it
was admitted on* rather than at its turn — a weaker statement than the one proved
here, and one the lead should accept explicitly before it is built. `workspace new`
is **not** in that class: it emits an audit event, so its position in the event log
is observable, and 671's acceptance criterion includes the ordered event log.

## Caps, and two things the lead should settle

`mochid.service` passes no `--land-hard-ms`, so production runs `Limits.landHardMs`'s
600 s default, while C27-R-concurrency records production's planning cap as 1,800 s.
On a copy of today's store (change 672) a `mochi conflicts` does not finish inside
600 s: its child was killed at 600.2 s and the request refused, "nothing of it was
written", with the daemon still serving. So either the deployed binary has a
different default or the 1,800 s record is wrong, and either way `conflicts` on
today's store is refused rather than slow. That is C27-R-resolve-cost's territory,
not this change's, but it decides what the replay above means in production.

`--plan-pool` defaults to 4 because nine concurrent attempts measured *slower* than
four on the test machine (every attempt's `plan_ms` tripled). The box is dedicated
and has `CPUWeight=1000`, so it may do better with more; the number to watch is the
cgroup's peak against `MemoryMax=16G`, because the most attempts at once is
`pool + 1` and each is a fork of a multi-gigabyte process.

## Two bounded limitations in the lane itself

* An attempt waits for a pool slot (`poolTake`), and only the head ticket's *retry*
  skips the pool. So if the head ticket's **first** attempt loses the race for a slot
  to a later ticket's, it waits one pool round longer than it needs to. It is
  bounded by one round and was not observed — in every measured round the head
  ticket took a slot at once (`queue_ms=1`, then its own `plan_ms`) — because
  `handle` starts attempts in admission order. Reserving a slot for the head would
  remove even that.
* `--plan-in-process` now has several attempts measuring memory growth against one
  shared parent RSS, so its per-attempt memory cap is conservative there. Production
  plans in children, each with its own `RLIMIT_AS`, where this does not arise.

## The nine-request replay, on a production copy

Seed: `mochi clone https://mochi.kirancodes.me` on 2026-12-12, 1,344 records, main
change 672. `objects` 66,195,466 bytes sha256
`ba93283ad3b41c6eed8683edb01cb90b53d902d40ae143bfde25fed85580d9d0`; `log` 36,833
bytes sha256 `5cb48b34b7d63db8cd35a0d2e539542618db1a80b69f3b93bd5a4d2227987159`.
Both binaries are the same tree with only `spec/Mochid.lean` differing. Each run
starts a real `mochid serve --hot` in a fresh copy on loopback with no token,
after `mochid flags-table` as production has, and fires nine concurrent requests
over HTTP. Production was not touched; the store's bytes are hashed before and
after. Reproducer: `tools/diag/c27-planlane/`.

### Nine `workspace new` (671's captured official request)

The before and after ran back to back, so the test machine's load is the same for
both. It is a shared laptop: three other fleet agents' Lean builds were running, so
read the ratio and the shape, not the absolute seconds.

| | whole round | 1st reply | 5th | 9th reply | peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| one FIFO worker | 19.557 s | 2.357 s | 11.379 s | **19.539 s** | 1808 MB |
| lane, `--plan-pool 4` | 4.786 s | 2.106 s | 3.837 s | **4.775 s** | 2021 MB |

**4.09x on the ninth reply and on the whole round.** `objects` and `log` sha256
unchanged and equal to the seed in both runs. All nine replies 16,973,816 bytes,
sha256 `416554dbf683e8b6f402ce90cd598c4370e8d7b453b32b415bec7d2fd3bc1d6c`, in
every run of this fixture.

The journals say why. Before: a staircase — 2324, 4632, 6940, 9096, 11341, 13439,
15559, 17299, 19502 ms, `concurrent=9` throughout, one worker at ~2.3 s each.
After: pool rounds — `queue_ms` 1, then 2080-2084, then 3814, then 4750, with
`plan_ms` 1297-2084, `wait_ms` 0 for seven of the nine (their plans were already
waiting when their turn came), and `replanned=0 cand=ws` for all nine. A round
that advances no generation replans nothing, which is `runFIFO_eq_serial` with
`advance` held, and is what 671's prototype measured too.

An earlier pair under light load gave 7.183 s against 3.171 s for the ninth reply,
with the first reply slower (0.791 s against 1.277 s) because a plan now goes
through a forked child and a pipe. 671 saw the same first-reply cost.

### Pool size: more is not better

| | 1st reply | 9th reply | peak RSS |
| --- | ---: | ---: | ---: |
| `--plan-pool 4` | 1.277 s | 3.171 s | 2044 MB |
| `--plan-pool 9` | 4.333 s | 4.333 s | 2134 MB |

At nine, every attempt's `plan_ms` rose to 3536-4300 ms against 876-1256 ms at
four: the attempts contend and the round gets *slower*. Hence the default of 4.

## Where a planner child's time goes

C27-R-concurrency asked why a landing's planner child starts about 60 s after the
parent (60.51 s measured there) rather than the 14 s link measured for change 641.
Every step between the dequeue and the fork is now timed on its own — `gate_ms` for
the hot gate, `rows_ms` for the flags table, `prep_ms` for a resolve's
`withFlagReads` — and `landprobe.sh` samples when each forked child actually
appeared, from `/proc/<pid>/stat` field 22 against the daemon's own, as the
read-only box script did. For `conflicts` on a copy of change 672:

```
mochid: attempt kind=agent:conflicts gen=0 gate_ms=0 rows_ms=0 prep_ms=0 plan_ms=600259 where=child
```

Everything before the fork is zero, and the sampler agrees: that child appeared
1.7 s after its request arrived. All of the time is inside the child computing the
plan, so on this store there is no pre-fork gap for a query. Three candidates are
ruled out with reasons, not only with timings:

* `gateOn`/`hotGate` is `ordOK st` and a `HashSet` of the change ids, and `ordOK`'s
  `depsOf st i` is `st.changes[i]?` — one hashmap lookup per change, so it is linear
  in 1,344 records, not quadratic.
* `rowsFor` returns the kept rows immediately when `.mochi-flags` matches
  (`k.m == M.length`). Its 35 s is the *cold* path, which is what `mochid
  flags-table` exists to avoid and which production runs.
* the old code never called `gateOn` for `conflicts` at all — `job.path.set` covers
  only land, refresh and resolve — so a query could never have shown a gate cost.

The same line for a `land` and a `refresh` is not in this session: both exceed the
600 s cap on this store, and the probe run was stopped when the defect below was
found. The instrumentation and `landprobe.sh` are here, so it is one command on the
box, or on any machine where the planner finishes.

## A defect this instrumentation caught in this change

The first version of the lane treated a candidate whose child had been ended at its
cap as *stale*. Such a candidate carries no generation, so the freshness test said
"plan it again" and it was planned a second time — the cap spent twice, which is
the very wait this change exists to remove. It showed up as a second planner child
appearing moments after the first was killed. A `.capped` candidate is now a
refusal before the freshness test is reached, which is exactly what the serial
worker did with a capped plan. The journal also distinguishes the three cases now
(`cand=ws|plan|capped-time|none`), so "no candidate", "a candidate the cap ended"
and "a wasted speculation" are not one field.

### A mixed round: one request that exceeds its own cap, eight cheap ones

This is where the FIFO commit lane's limit shows, and it is worth seeing both ways
round. `conflicts` on this store does not finish inside the 600 s planning cap, so
it is the pathological request; the other eight are the same captured
`workspace new`.

**The expensive request last** (`mixed9last`: eight `workspace new`, then
`conflicts` 0.3 s later), with the lane and `--plan-pool 9`:

```
1 workspace-new 200 3.181     5 workspace-new 200 3.180
2 workspace-new 200 1.798     6 workspace-new 200 3.114
3 workspace-new 200 3.174     7 workspace-new 200 3.174
4 workspace-new 200 3.182     8 workspace-new 200 3.174
```

All eight answered in 1.80-3.18 s while `conflicts` was still planning in its
child. Their journal lines show `cand=ws replanned=0` and `wait_ms` 0-1322: their
plans were computed while the ones before them committed.

**The expensive request first** (`mixed9`: `conflicts`, then the eight), with the
unmodified daemon:

```
0 conflicts     ERR 600.211
1 workspace-new 200 607.718     5 workspace-new 200 601.919
2 workspace-new 200 600.699     6 workspace-new 200 604.463
3 workspace-new 200 605.249     7 workspace-new 200 606.645
4 workspace-new 200 603.670     8 workspace-new 200 602.885
```

The `conflicts` child was killed at 600.197 s and the request refused — "nothing of
it was written", the daemon still serving, so the cap itself works. But every one of
the eight requests behind it waited the full 600 s, for about 790 ms of work each.
That is the production complaint in one picture: what agents feel is the queue, not
the cap.

With the lane, the eight behind it still wait: the commit lane is FIFO, so a
pathological request at the *head* holds up the plans already computed behind it.
Parallel planning turns the queue's sum into its max; it does not reorder the queue.
The honest summary is that this change fixes the many-expensive-requests case that
C27-R-concurrency measured in production (5-10 queued, 20-76 minute waits) and does
not fix one-request-at-the-head.

A note for whoever repeats this: a 600 s cap makes each mixed run take ten minutes.
Pass `--land-hard-ms 60000` (or 5000, as C27-R-concurrency did) to see the same
shape in a tenth of the time; the queue effect does not depend on the cap's value.
