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
own (`forks.log`), so the gap between a request arriving and its child running is
measured rather than inferred. `summary.txt` collects that with the `attempt` phase
lines.

Both scripts start the daemon in `OUT` on port 7999 (`7998` for the probe);
`PORT=` overrides. Give `OUT` a new directory each time.
