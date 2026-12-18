# Loaded boot replay

Build with `LEAN_NUM_THREADS=6 nice lake build loaded_boot_profile` here.
Run `.lake/build/bin/loaded_boot_profile MODE STORE OUTPUT` under the shared
`/tmp/mochi-footcheck.lock`, one production-sized run at a time. This reads
only `.mochi/objects` and `.mochi/log`; it never writes the input store.

Modes:

* `sharedrows`: the previous hot boot's certified state-and-rows replay.
* `plain`: the early-compiled `SnapT.bootArrays` state loader.
* `linear`: the `FState.loadB` call with the imported linear-log substitution.
* `new`: `LoadedReplay.load`, with an object hash cache, reversed log and
  certified shared-history dependency merges.

Every mode retains the loaded state through a complete `LoadedFlags.fromState`
call. The output is the full flagged-row representation, including order and
every flag; compare it byte for byte. A missing direct result is an error.
For `sharedrows`, this final flags call is deliberately redundant: the `loaded`
phase already includes the old row replay, so compare that phase with the new
`loaded` plus cold `flags` phases when assessing boot. A warm daemon can reuse
its saved flags instead. Wall time after `retained_main` also includes teardown.

Each phase prints monotonic time, elapsed milliseconds and Linux resident and
high-water memory. Wrap a run with `/usr/bin/time -v` for the complete process
peak. These are shared-host measurements, not production-box timings.

`LoadedReplay.load_eq`, `snapshot_eq` and `fast_eq` identify the entire new
loader and clean-boot continuation with the old ones for arbitrary byte arrays,
including all error cases. The existing-state flags producer retains its
original load and invariant assumptions. No recovery transition or request
planner is changed by this diagnostic.
