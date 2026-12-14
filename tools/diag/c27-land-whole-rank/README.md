# Whole existing big-land planner trace

See [the ranking](../../../coord/C27-R-land-whole-rank.md) and
[structured evidence](../../../coord/C27-R-land-whole-rank-evidence.json).

This diagnostic follows the existing x86-64 Linux native functions. It changes
neither Lean source nor the executable file. It traces only a daemon it launches
on its own private copy. It does not call an inferior function. GDB temporarily
sets breakpoints, so observed wall time includes stops. Native task CPU and
run-queue wait counters distinguish computation from some of that delay.
No function-level samples require unwinding the stripped/generated Lean frames.

The exact measured executable and immutable fixtures remain local on aws-dev:

```text
.worker/c27-land-size-third/mochid.marks1021
.worker/c27-land-size/prefix794
.worker/c27-land-size/current.request.bin
.worker/c27-land-size/current.original.cobj
```

The binary is the final 1026 candidate despite the historical filename. Its
SHA256 is `77bc8029ef1622abd2ee57c3108df74dcc94c1ccbc529c7513331d5c281e013c`.
Request/seed hashes are in the evidence. Never run against a live store; never
replace the immutable seeds. Run at most one own heavy replay at a time.

From the store root, with an **unused** output directory, the assembled wrapper
for the same commands used in the final measurement is:

```sh
python3 ws/s4-land-whole-rank-head/tools/diag/c27-land-whole-rank/trace.py \
  .worker/c27-land-size-third/mochid.marks1021 \
  .worker/c27-land-size/prefix794 \
  .worker/c27-land-size/current.request.bin \
  .worker/c27-land-whole-rank/new-trace \
  --original .worker/c27-land-size/current.original.cobj
```

Requires `perf`, GDB, `nm`, Linux `/proc` and permission to trace one's own
processes. It samples user CPU at 99 Hz without collecting stacks, follows only
the child and detaches the parent. The local fake loopback credential is unrelated
to production. Raw perf records remain local. Symbol probes are intentionally
coarse; probing every parsed file/line would materially change the workload.

`replay-timestamps.py` adds monotonic request windows and birth-checked owned
process cleanup to the existing `c27-land-gap/replay.py`. `phase-gdb.py` records
function entry/return timestamps, CPU, exact task runtime and scheduler wait.
`summarize.py` pairs all child scopes, partitions the real callback without
double-counting inclusive helpers, and assigns flat samples to those same
intervals. Its tail-return normalization requires identical native runtime
counters and bounds observer callback skew. Parent/IPC and outer server/HTTP
remainders are explicitly separate; `queue_ms` overlaps planning.

The assembled `trace.py` wrapper was syntax checked; its constituent tracing,
sampling, summarizing and fixture commands were exercised in the final replay.
The original final run used equivalent generated local GDB/wrapper files.

Preserved local evidence lives in `.worker/c27-land-whole-rank/`:

- `control`, `sampled`, `traced-child`, `traced-final`: journals, process samples,
  replies, result hashes; generated `.mochi` stores are removed after verification.
- `phase-trace-final.jsonl`, `final-ranking.json`, `final-samples.perf.txt`:
  final boundary trace, complete phase partition and timestamped user leaf samples.
- `perf-flat-child2.txt`: valid untraced child leaf profile. The earlier
  `perf-flat-child.txt` used a global denominator and is excluded.
- `verification.json`, `verify-*.log`: all original ordered reads, edits and
  texts verified with `mismatches 0`, as well as complete store/reply equality.
- `traced`: failed first multi-inferior GDB attempt, excluded. The subsequent
  two child-only traces complete and land the same candidate cleanly.

Recalculate the final additive partition without replaying or rebuilding:

```sh
python3 ws/s4-land-whole-rank-head/tools/diag/c27-land-whole-rank/summarize.py \
  .worker/c27-land-whole-rank/phase-trace-final.jsonl \
  .worker/c27-land-whole-rank/traced-final/result.json \
  .worker/c27-land-whole-rank/recomputed-ranking.json \
  --perf-script .worker/c27-land-whole-rank/final-samples.perf.txt
```

No optimization is included. Existing 1026 proof/build/integration evidence
belongs to that unchanged binary; this documentation change adds no Lean theorem,
specification, axiom or trusted primitive.

## Current-head scheduler controls (C27-R-land-rerank)

[The follow-up ranking](../../../coord/C27-R-land-rerank.md) records native
head1086 after fast flags1082. It changes no runtime source. Use the same
immutable prefix794 and reconstructed795 request above, with the frozen current
executable `.worker/c27-land-rerank/mochid.head1086` (SHA256
`9df1b3c16e5c401252d1f86703cb90a23de05868a35852d628841d3a195d8f96`).

For an untraced private replay, add `--sched --wait-flags`. `--sched` records
all owned task counters plus the launcher's CPU-cgroup ancestors and shared
host pressure. Run `scheduler.py OUT` afterward. Its 250ms polling maxima are
**lower bounds**, not exact exit counters. `trace.py --sched --wait-flags`
reads the actual selected callback thread at each native boundary and checks
exact wall/CPU/runtime/wait conservation; callbacks spanning multiple threads
are refused rather than subtracting different threads' counters.

`--nice N` is the nonnegative increment passed to `nice -n N`, default10 as
before. `--nice 0` retains the launcher's priority; it is normal only when the
launcher is normal. Always use the **observed** values in samples. This option
cannot raise a fleet-run job back from nice10 to normal, and these aws-dev
normal-priority controls do not authorize raising fleet priority on production.
The measured untraced order is10→0→0→10, one job at a time; a matching nice10
GDB phase run follows the first control. All five included runs have identical
replies, objects, logs and saved flags. No production wait or speedup is inferred
from a single GDB run on a shared, lower-priority copy.

The wrapper loads its GDB Python script with `exec(compile(open(...)))` in the
debugger, avoiding GDB `source`'s literal handling of a quoted filename. An
actual no-inferior GDB preflight checks `probes-ready` before replay. The first
old-wrapper attempt is excluded because no boundary probes were installed.

The current refined field-reader envelope includes the native field reader and
its following `lean_apply_3` dispatch/return interval up to the undecided-reader
entry. It does not claim the whole interval is field logic or deallocation.
Raw counters and the first unseparated ranking remain in the local evidence.
The old1048 trace still regenerates the same total time/counters under the new
conservation checks; no old runtime measurement is rescaled.
