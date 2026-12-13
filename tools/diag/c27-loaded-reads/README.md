# Loaded everyday reads

These are four focused command profiles and output checks, not a general
scoreboard. All expensive work runs on a private production-store copy. The
daemon binds loopback with `--no-mapped --hot --plan-pool 1`; this work does not
measure or modify the mapped status planner.

Build from `spec/` with `LEAN_NUM_THREADS=6 nice lake build mochi mochid
loadedreadcost`. From the repository root:

```sh
python3 tools/diag/c27-loaded-reads/replay.py \
  spec/.lake/build/bin/mochi spec/.lake/build/bin/mochid \
  /path/to/private/store /tmp/new-loaded-read-run \
  --time /path/to/gnu/time --expect-control

python3 tools/diag/c27-loaded-reads/check.py \
  /path/to/old/mochi /path/to/old/mochid \
  spec/.lake/build/bin/mochi spec/.lake/build/bin/mochid

LEAN_NUM_THREADS=6 nice spec/.lake/build/bin/loadedreadcost \
  /path/to/private/store /tmp/new-loaded-phase-run
```

`replay.py` reflinks the private store's `objects` and `log` into a new output
directory, boots its own daemon, and creates its workspace through Mochi. It
times complete CLI processes with `perf_counter_ns`, saves complete stdout,
stderr, curl timings, GNU-time client RSS and the daemon journal. Boot and
workspace setup are reported separately. It verifies clean and dirty status,
and that all read commands leave both store files byte-identical. It stops and
reaps only its own process group. It does not contact production or copy source
between workspaces. The fixed path and change 795 are the original Cove cases;
use a compatible Cove store.

The optional control removes the client's empty `Expect:` header before adding
`Expect: 100-continue`. Appending both headers does **not** force this control:
curl honors the first empty value. Curl's write-out goes to a separate file,
never stdout or a log of request headers.

`check.py` uses tiny private stores and compares old client/server, new
client/server, and new client/old server. It checks 13 cases in each arm,
including invalid UTF-8, a numeric filename, JSON, empty log, missing file/change
exit codes and diagnostics, and a landing followed by a read from the new
generation. All comparisons cover exit code, whole stdout and whole stderr.
The new-server arm also runs 15 consecutive empty-log reads with six Lean
workers. Each must finish within five seconds: the former blocking deadline
tasks caused 30-second stalls after enough fast requests filled the worker
pool. This is a liveness regression bound, separate from the Cove timing goal.

`loadedreadcost` times forced I/O: complete encoded plans and complete response
bodies are written inside each timed phase. It compares the complete old/new
status Plan encoding and all three CLI outputs, rather than timing a lazy
binding. A sub-millisecond result may display as 0 ms; process-level timings
come from `replay.py`.

Raw measurements and their provenance are in
[`coord/C27-R-loaded-reads.md`](../../../coord/C27-R-loaded-reads.md).
