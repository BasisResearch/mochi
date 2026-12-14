# Whole small-land pairs

Build two official Mochi checkouts: the pinned control change and the head
being tested. Freeze their mochid executables outside the workspaces. Stop
all own builds and cache publication before the series. Record the source
changes separately from the executable hashes; these are local rebuilds.

Before freezing native executables, rebuild their project objects with one
compiler. A source-valid cache can contain Clang objects while local changes
compile with the Nix toolchain's GCC wrapper. A normal incremental `lake build`
does not make that a controlled source comparison. The final ELF's `.comment`
can list both compilers because its runtime libraries also contain them; inspect
module objects and unchanged hot machine code as well.

`fresh_native.py SPEC NEW_MANIFEST --cc /absolute/path/to/gcc --source CHANGE`
removes generated native outputs and their traces, retains kernel objects and
generated C, and runs `nice lake --no-cache build` with six Lean threads.
It keeps the toolchain's linking driver and fixes its underlying compiler.
The current helper expects GCC project objects and records every observed
producer, compiler/driver hashes and flag hashes. Run one build at a time.
Do not call `mochi build-cache get` again before the experiment. When running
subsequent Lake checks, keep `LEAN_CC=NEW_MANIFEST.cc` and the same `CC` so
Lake uses that same driver. Kernel-checked objects can be reused independently.

Pass `--before-native BEFORE_JSON --head-native HEAD_JSON` to the paired
harness. It requires identical compiler/driver/flags/producers and verifies
that each frozen executable matches its manifest. Without manifests the
result is marked compiler-unverified. For two five-pair comparisons sharing
a head control, add `--candidate PATCHED_MOCHID --candidate-native PATCH_JSON`.
The fifteen fresh runs are A/B/C, C/B/A, A/B/C, C/B/A, A/B/C: both adjacent
comparisons alternate order, and the five B controls are explicitly shared.

Use a private full production-history clone. A generated workspace must be
based on its **single frontier head**. A clone taken during concurrent lands
can have several heads: run `mochi merge-heads --agent private-fixture
--intent 'private small-land benchmark single head'` on a separate private
copy first. This adds an empty merge through Mochi and preserves content.
Do not repair the fixture by changing its objects, log or conflict guards.
The profile driver rejects a multiple-head fixture before capture.

Prepare `.mochi-flags` with `mochid flags-table`, then use
`smalllandprofile COPY /tmp/small-input capture`. Both steps are setup,
outside the timers. The capture generates one README-line edit, a matching
base/import graph and the exact flags table. Record the original production
prefix and any private empty merge separately.

From the repository root, using unused result paths:

```sh
flock /tmp/c27s4-footcheck.lock python3 tools/diag/c27-small-five/pairs.py \
  BEFORE_MOCHID HEAD_MOCHID COPY /tmp/small-input.request.bin \
  /tmp/small-input.flags NEW_RESULTS \
  --before-change 1097 --head-change HEAD --fixture-change COPY_HEAD
```

The order is before/head, head/before, before/head, head/before, before/head.
Each of the ten runs starts a fresh private loopback daemon and reflinked
store with the same request and flags, loaded/hot mode, one normal forked
planner and the same caps. Boot is excluded. No production request is made.
The existing `c27-land-whole-rank/replay-timestamps.py` forces the entire HTTP
body and waits for flags/publication; `scheduler.py` records owned-process
CPU/run-queue lower bounds, observed nice values, load and cgroup throttling.

Require a fresh clean next change, generation zero, concurrency one, zero
replans, and identical complete replies, objects, logs and saved flags in
all ten runs. A refusal or retry is an error, never a fast-land sample.
The seed and frozen executables are checked again at the end.

`evidence.json` retains every timing and receipt, the exact order, all five
paired ratios and the arm medians. Raw directories retain complete response
bytes, journals and scheduler samples. Do not select the fastest pair or
infer exact exit CPU counters from the 250 ms sampled lower bounds.

For the actual native child trace, using another unused result path:

```sh
python3 tools/diag/c27-small-five/probe.py MOCHID COPY REQUEST FLAGS TRACE_OUT \
  --gdb /path/to/gdb
```

This reuses main's `phase-gdb.py` and replay driver, follows only the owned
planner child and detaches its parent. It makes no inferior calls or native
file edits. It records current-thread CPU/runtime and state reference counters
at the build-read entry. The field-slot annotations correspond to the16-pointer
`FState` layout in `Impl/Fast/Store.lean`; verify that layout before reusing them
on a changed structure. Negative RC means thread-shared in this Lean runtime.

Standalone forced phase clocks are diagnostics, not an end-to-end ranking.
Thunk publication can mark returned closure captures as shared, so a prior
force can change later work. More subtly, a freshly loaded standalone state
can be single-threaded while the daemon has already shared it when publishing
its boot snapshot. Verify the actual callback; fresh processes alone do not
make the two sharing states equivalent. Inclusive helper times must not be
added together, and traced wall clocks include debugger stops.

After building the snapshot refinement, run `check_calls.py MOCHID
SMALLLANDPROFILE`. Require the actual cached snapshot callback to reach the
array comparator and the diagnostic to retain its independent old body.
An unpatched daemon must fail. `smalllandprofile check` compares complete
build/memo results, including missing caches and invalid memo entries.
