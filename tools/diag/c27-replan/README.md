# Replan reuse on an isolated production copy

Build the native driver and daemon in `spec` with `LEAN_NUM_THREADS=6 nice lake
build mochid replancheck`. The driver only reads its input store. Each replay
arm creates a separate reflink copy, binds loopback, starts its own daemon, then
cleans up that process group. Run one heavy experiment at a time.

The built-in generator targets a production prefix before the per-item board
split (the evidence uses prefix794). It refuses a seed without the combined
board; newer layouts need a supplied frozen A/B request pair. Generate with:

```
replancheck capture /path/to/production-copy /tmp/replan-requests
```

A appends to README. B reformats the production board with indentation and extra
blank lines, preserving its JSON value. This is a generated changed-document
workload, not a captured journal request. Both requests start on the same exact
production view; A commits under B, forcing a generation change and a real B
replan. Supply a matching `.mochi-flags` beside the seed's `.mochi` directory.

Run discard/retain, then reverse their order, with the same frozen binary and
request directory:

```
python3 tools/diag/c27-replan/replay.py BINARY SEED REQUESTS /tmp/discard --discard
python3 tools/diag/c27-replan/replay.py BINARY SEED REQUESTS /tmp/retained
```

The two-slot pool and explicit1,800-second planning deadline are identical in
both arms. The memory cap keeps its default. Each request must actually land;
HTTP200 alone is insufficient. `--discard` uses the same planner and child
packet, but drops the retained memo before a subsequent attempt.

```
python3 tools/diag/c27-replan/compare.py /tmp/discard /tmp/retained
```

The comparator checks complete response and object/log bytes, both landings,
and events with only their wall-clock `ts` field removed. It reports every
arm's initial/replan times and individual-process peak memory, as well as all
arms' aggregate; retain every arm when assessing performance.

For a frozen production resolve, also run:

```
replancheck SEED REQUEST /tmp/differential
```

That compares the original and new raw and guarded Plans before and after an
actual next production object in the raw suffix, falling back to an explicitly
reported empty merge when no next object exists. It changes the comparison
intent to avoid retrying that production object's original request. It checks
fresh allocation, packet round trip, and an overlapping-document cache control.
