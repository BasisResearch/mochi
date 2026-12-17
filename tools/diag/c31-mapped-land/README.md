# Default-cap mapped land comparison

`bench.py` measures complete, fresh lands through loaded and mapped loopback
daemons built from the same source. It changes only private copies of an
immutable production-sized seed. It makes no production requests and does not
change the reader default, memory cap or time cap.

Build from the chosen numbered workspace first:

```sh
cd spec
nice env LEAN_NUM_THREADS=6 MOCHI_LEAN_THREADS=6 lake build mochi mochid
cd ..
python3 tools/diag/c31-mapped-land/bench.py \
  --bin "$PWD/spec/.lake/build/bin" \
  --fixture /tmp/frozen-store \
  --flags-cache /tmp/frozen-store/.mochi-flags \
  --out /tmp/new-land-comparison --pairs 5
```

Use Linux with readable `/proc` and Python 3.11 or later, without `-O`.
The output must be new and outside the seed. The optional flags cache must be
from that seed; otherwise omit it and allow normal boot preparation. The seed
must have a single clean head and a root `README.md`. The runner takes both
fleet measurement locks, in order, before booting either daemon. Native
binaries are frozen in the output; their hashes and both input-store hashes
are recorded. Only `objects`, `log` and the optional flags cache are copied;
server workspace reservations and credentials are not copied.

Boot and workspace creation are separate from landing time. Both daemons stay
resident, but requests run serially in AB/BA order. Only the active arm is
sampled: walking an idle loaded parent's `smaps_rollup` is unnecessary observer
work during the mapped arm. Each pair appends the same README line, with the
same agent and unique intent, then waits for the whole CLI call and its effects
using `monotonic_ns`. A retry, refusal, non-clean receipt, missing append, or
observed replan fails the run. No lazy Lean expression is used as a timer.

Each pair compares complete stdout/stderr, resulting `objects`/`log`, and all
workspace files, executable modes and symlink targets. Only the loopback
endpoint is decoded and validated in remote metadata; every remaining byte,
including newline bytes, is compared. The input seed is checked unchanged.
Raw replies, request-specific journals, memory samples and structured results
remain in the output. `result.json` reports client, whole-server and planner
medians separately. It retains every sample; it does not silently discard a
slow pair or fail merely because a performance ratio misses a target.

Memory is sampled every 200 ms across all daemon threads' children. Reported
child `VmHWM` is an observed kernel high-water mark and can miss a short-lived
final peak. Simultaneous aggregate RSS double-counts fork-shared pages; use
the accompanying aggregate PSS when assessing physical memory. Parent boot
HWM is distinct from parent resident memory during a land. Cleanup terminates
only the process groups started by the runner. Large completed private stores
may be removed after retaining the input hashes, results, replies and journals.

## Broad native phases

`profile.py` uses the existing GDB phase observer, with coarse native function
entry/return probes. It launches its own private mapped daemon and attaches
only to that process. Linux Yama permission is granted in that daemon alone
to the driver and its descendants; no global sysctl or capability is changed.
It follows the planning child, makes no inferior function calls, and leaves
source and executable bytes unchanged.

```sh
python3 tools/diag/c31-mapped-land/profile.py \
  --bin "$PWD/spec/.lake/build/bin" \
  --fixture /tmp/frozen-store \
  --flags-cache /tmp/frozen-store/.mochi-flags \
  --out /tmp/new-land-profile \
  --gdb /path/to/gdb \
  --phase-script tools/diag/c27-land-whole-rank/phase-gdb.py
```

This requires GDB, `nm`, x86-64 Linux and permission to trace one's own process.
`profile.json` contains native process CPU, callback-thread runtime and
scheduler-wait counters. Scopes are **inclusive and may overlap**; do not add
nested scopes. An absent scope may have been inlined or skipped. Instrumented
wall times include breakpoint overhead and are excluded from performance
claims. Use the untraced alternating runner for those claims.

The callback-envelope lambda is checked against generated `Mochid.c` for the
recorded source 1821. Compiler-generated lambda numbering can change between
versions; confirm that boundary before interpreting a new binary's envelope.
