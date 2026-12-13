# Cove operation scoreboard (C27-T)

`scoreboard.py` starts a real loopback daemon on a **new private data copy**,
creates a private Git origin and runs corresponding operations against both.
It never contacts production. It never pushes to the supplied Git seed or to
GitHub. Both input stores remain read only. Use an output directory that does
not exist. Linux `/proc`, GNU `time`, `cp`, Git and Python 3.12+ are required.

The checked measurements and artifact identities are in
[`coord/C27-T-scoreboard.md`](../../../coord/C27-T-scoreboard.md).

The isolation, loopback and process-memory approach follows the existing
[`tools/remote/pathcache_test.py`](../../remote/pathcache_test.py) diagnostic.
The multilean tools measure build/cache workloads; this scoreboard exercises
completed user commands and their resulting content, avoiding lazy Lean timing.

```sh
# Use the provided Cove store, not a live production directory. The Git input
# must be the corresponding Cove history; initial checkout SHA256 checks reject
# mismatched inputs before operation measurements.
python3 tools/diag/c27-scoreboard/scoreboard.py \
  --mochi /absolute/path/to/mochi \
  --mochid /absolute/path/to/mochid \
  --seed /absolute/path/to/cove \
  --git-seed /absolute/path/to/cove.git \
  --out /absolute/path/to/a-new-run \
  --gnu-time /absolute/path/to/GNU-time \
  --repeats 3 --timeout 1900 --daemon-arg=--hot

python3 tools/diag/c27-scoreboard/report.py /absolute/path/to/a-new-run
# Or reproduce the landed table without the temporary data directories:
python3 tools/diag/c27-scoreboard/report.py coord/C27-T-scoreboard-results.json
```

On the fleet's shared host, wrap the whole run in
`flock /tmp/c27s4-footcheck.lock nice -n 10 ...`; on the serving box, run it
through `fleet-run` as required by the fleet skill. Heavy work stays on the
private copy. The normal daemon limits remain in effect unless explicitly
passed as `--daemon-arg=...`. The harness timeout is a client-side backstop;
its expiry is a failure, never a completed-operation time.

`--repeats` repeats reads, workspace creation, clones and no-op pulls. The
nonempty land, pull, refresh and resolve are each executed once on controlled
state transitions. The report prints the actual sample counts. Repeat whole
runs for independent mutation samples; use the same binary and seed identities.
No page-cache dropping or global process control occurs. Output goes to regular
files, and each operation waits for its subprocess to exit. Timing includes the
GNU-time wrapper equally for both systems, process launch, transport, response
serialization and output writes. A blocking wait avoids Python's timed-wait
polling backoff. The timeout watchdog runs in a separate thread.

`--stage reads` and `--stage writes` run independent stages on fresh copies.
`--skip clone`, `--skip pull-clean` and `--skip pull` avoid repeating expensive
Mochi cases already recorded; cheap Git pull counterparts remain measured.
`--stage conflict` accepts an already prepared, open-conflict Mochi copy and
the corresponding Git object directory containing `side-b`; it merges that
branch in its new private checkout before timing conflicts and resolve. This
allows a failed earlier operation to be reported without losing later cases.
The initial fixture, controlled mutations and prepared-case ancestry must be
recorded when combining stages. A failed pull stays a failed sample; independent
refresh and conflict cases continue. Exit zero means the measurement stage ran
to completion, not that Mochi met the dogfooding bar.

| Operation | Mochi | Git comparator |
| --- | --- | --- |
| clone | default clone, full store, no checkout | bare clone over `file://`, `--no-local` |
| clone-head (additional) | `clone --head`, current files, history remote | `clone --depth 1` with checkout, `--no-local` |
| pull | pull one new change into an existing store | fetch the corresponding new commit |
| pull-clean (additional) | already-current store pull | already-current fetch |
| status | `workspace status base` | `status --porcelain=v1` |
| log | latest 20 changes | latest 20 formatted commits |
| show | current bytes of `kitty/screen.c` | `show HEAD:kitty/screen.c` |
| blame | provenance of every line of that file | `blame kitty/screen.c` |
| workspace-new | workspace on head | detached `worktree add` on head |
| land | snapshot and land a new file | stage, commit and push the same file |
| refresh | refresh an old workspace preserving a disjoint local edit | `pull --rebase` preserving a corresponding local commit |
| conflicts | list a real open same-line file conflict | list unmerged paths |
| resolve | land chosen content and close the file/landing flags | stage chosen content, commit merge and push |

Git's loopback-free file transport is intentional: the goal is to beat ordinary
local Git plus a local origin. No simulated network delay is added to either
side. The original Git DAG can contain merged ancestry beyond the imported
first-parent history; counts and the pinned Git head are recorded. The initial
and resulting checkout contents must match. These mappings do not equate Git's
unmerged index with Mochi's richer durable flags, or a head-only clone with a
full history clone. Both clone cases are reported separately.

The harness checks all stored file blobs by SHA256 (symlinks use their link-target
bytes, as Git stores them), and separately reports executable/symlink mode
differences. Identical blob hashes never imply identical filesystem modes.
It also checks exact successful clone/pull objects and log
bytes, show bytes, log entry counts, blame source lines, preserved refresh edits,
and the real conflict lifecycle through no open items after resolve. Setup is
recorded separately. An open-conflict visibility probe establishes the timing
precondition; a post-resolution probe verifies closure. These probes and their
latencies remain in setup evidence, including stale replies after an acknowledged
landing. The first preparation can build `.mochi-flags`; if supplied,
the daemon validates the copied table against its store prefix. Preparation and
daemon boot are not silently included in one command or hidden as a fast request.

`samples.json` records raw monotonic wall times, exit status, GNU-time client
peak RSS, output sizes/hashes and daemon memory windows. Kernel peak RSS for a
client command includes its foreground descendants (the maximum process peak,
not their simultaneous sum). The daemon sampler walks only the owned daemon's
descendants every 10ms and records current/window peaks and lifetime `VmHWM`.
Its RSS sum double-counts shared fork pages and sampling can miss very short
peaks. A process `VmHWM` above the 1 GB bar is conclusive failure; a sampled
number below it alone is insufficient proof of a strict bound. Client and daemon
memory are separate columns; an isolated planner's memory is never substituted
for a daemon's footprint. One decimal GB is 1,000,000,000 bytes.

For supplemental mirror measurements, build the **existing** `tools/mread/mread.c`
beside the selected client and add `--warm-mirror`. The harness performs a real
`mochi mirror` sync and uses the normal 60s freshness rule, without touching
timestamps. It times `mochi` CLI dispatch to that reader, compares output bytes
with the daemon's replies, and retains the remote rows too. The mirror's one-time
sync/build cost is setup; a failed sync is retained and core cases continue,
without a mirror performance claim. An optional adjacent reader is explicitly different
from an installed production bundle that lacks that reader.

```sh
C27_MOCHI=/absolute/path/to/mochi \
C27_MOCHID=/absolute/path/to/mochid \
C27_GNU_TIME=/absolute/path/to/GNU-time \
PYTHONDONTWRITEBYTECODE=1 \
pytest -q -p no:cacheprovider tools/diag/c27-scoreboard/test_scoreboard.py
```

This regression builds a three-change data fixture, runs every operation in both
systems, creates and closes a real conflict, and checks input immutability. All
daemon process groups started by the harness are stopped in `finally` cleanup.

For a transfer-only reproduction of the client fix, `transfer.py` uses the
same blocking clock, GNU-time RSS recorder and private loopback daemon, then
checks exact objects/log SHA256 after full clone, no-op pull and one-change
pull. It prints `mismatches 0` only after the complete workflow succeeds:

```sh
python3 tools/diag/c27-scoreboard/transfer.py \
  --mochi /absolute/path/to/mochi --mochid /absolute/path/to/mochid \
  --seed /absolute/path/to/cove --out /absolute/path/to/new-transfer-run \
  --gnu-time /absolute/path/to/GNU-time --daemon-arg=--hot
```

Use the shared heavy-test lock as above. This diagnostic never invokes Git.
`tools/remote/test_pull_client.py` exercises the client against an independent
64 KiB-capped HTTP peer, including a valid 1,500-change log over that cap,
divergence, malformed stores, interrupted recovery and upgrade replies.
