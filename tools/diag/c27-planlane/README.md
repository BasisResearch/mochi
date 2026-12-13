# C27-R-planlane: the nine-request replay against a real `mochid`

These two scripts measure the parallel-planning lane end to end: a real
`mochid serve --hot` on a **copy** of a production store, over loopback, with no
token. Production is never touched, and each script hashes the store's bytes before
and after so you can see it did not write.

They need `bash`, `curl`, `xxd`, `awk` and the `mochi` client (`CLI=` to point at
one). No Python, so they also run on a box that has none.

## Get a copy of the store

```sh
mochi clone https://mochi.kirancodes.me seed     # objects + log, over the read path
```

## Nine concurrent requests

```sh
tools/diag/c27-planlane/replay.sh BINARY seed OUT MIX [mochid args...]
```

`MIX` is one of:
- `wsnew9` — nine copies of the captured official `workspace new` request
  (`../concurrency-bench/request.hex`, 671's fixture, so the two are comparable);
- `mixed9` — one `mochi conflicts`, then eight `workspace new` 0.3 s later. The
  expensive request is **first**, so this shows that FIFO commit still blocks the
  queue behind it;
- `mixed9last` — the eight cheap ones first and `conflicts` 0.3 s later. This shows
  what parallel planning buys: they are answered while it plans.

It writes `summary.txt` (round time, store hashes before/after, every reply's size
and sha256, each request's client wall time, and the daemon's journal lines) plus
`journal.log` and `client.log`. Run the same `MIX` against an old and a new binary
and compare. The journal's `queue_ms plan_ms wait_ms replan_ms replanned cand=`
fields are the per-request split; `attempt ... gate_ms rows_ms prep_ms plan_ms` is
the split of one planning attempt, for requests planned in a child (a
`workspace new` on a single head is answered without one, so it has no attempt
line).

## Where a landing's time goes before its planner child is forked

```sh
tools/diag/c27-planlane/landprobe.sh BINARY seed OUT [mochid args...]
```

Starts a daemon on a copy, makes a workspace against it, edits one file, then
refreshes and lands it. While that runs it samples the daemon's forked children and
records when each appeared, from `/proc/<pid>/stat` field 22 against the daemon's
own (`forks.log`). This interval includes boot and earlier commands; it does not
measure request-to-child or fork latency. Use `../c27-child-start/probe.py` to
anchor child starts to client commands and measure readiness separately.
`summary.txt` collects the process-start intervals with the `attempt` phase lines.

Both scripts start the daemon in `OUT` on port 7999 (`7998` for the probe);
`PORT=` overrides. Give `OUT` a new directory each time.

## Choosing `--plan-pool`

```sh
tools/diag/c27-planlane/poolsweep.sh BINARY seed OUT [POOLS...]     # default 4 8 12 16
```

It runs the same rounds at each pool size and prints one table: round time, the
round's `memory.current` high-water mark (shared pages counted once — what the
service's `MemoryMax` actually enforces), the summed RSS of the daemon and its
planning children (an upper bound that double-counts what a fork shares), the
daemon's own `peak_mb`, how many candidates were replanned, and whether the store
bytes moved. Each round runs in its own cgroup, so its figures are its own rather
than a running maximum, and the sampling starts after `mochid flags-table` has
exited so the one-off table build is not counted.

**Read the rounds for what they measure.** `wsnew9` and `wsnew20` are *throughput*:
a `workspace new` on a single head is answered from the head texts without the
machine and **without forking a planner child** (`wsNewOnB_eq`), so those rounds say
nothing at all about what a pool costs in memory. `conflicts:N` is the memory round:
`conflicts` is the cheapest request that does fork, so N of them concurrently is N
planning children at once. `poolsweep.sh` writes `conflicts:pool` as "as many as the
pool allows", which saturates it. `mixed9` shows head-of-line blocking and is
dominated by the expensive request's cap, so it is near-useless for pool sizing —
it is in the default set for completeness, not for the decision.

Useful knobs: `MEMMAX` (each round's scope limit), `MIXCAP` (`--land-hard-ms` for
the rounds with an expensive request; the request does not finish on today's store
either way, so a short cap gives the same shape in a tenth of the time — set
`600000` for production's default), `ROUNDS`, and `POOLS`. A 20-request round needs
the admission limit raised past `Limits.lands`, which the sweep does with `--lands`.
