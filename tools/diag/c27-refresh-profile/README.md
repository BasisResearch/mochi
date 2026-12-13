# Refresh projection and merged snapshot keys

Build with `LEAN_NUM_THREADS=6 nice lake build` in this directory. No store is
modified by these native tools.

- `refresh_rows_profile STORE` breaks the cold flags loader into framing,
  object hashing, decoding, submission, landing, writer-index, stale-check and
  clean-check costs. This is a timed diagnostic, not a rollout benchmark;
  crossing IO boundaries can change sharing and allocation.
- `snapshot_keys_profile STORE` loads one state and compares the old and new
  complete ordered key lists for every zero/multi-dependency landing in main.
  It prints paired timings and must print `mismatches 0`.
- `open_projection_check` compares the new projection with the full `itemsC`
  provider on small landed states with concurrent edits, different read sets,
  five flag combinations per change, duplicate rows, missing ids, and five
  workspace filters. It must print `mismatches 0` and a nonzero positive count.
- `python3 check_calls.py BINARY` checks the actual linked call chains. The
  baseline binary must fail this check.

The exact full HTTP comparison reuses the landed harness in
`../c27-conflict-enum/replay.py`:

```
python3 ../c27-conflict-enum/replay.py BINARY SEED FIXTURE CLI NEW_OUTPUT
```

SEED contains only `.mochi/objects` and `.mochi/log` of the immutable production
main prefix804; FIXTURE is its complete1,534-file checkout, base804, no edits
and no reads. The fixture exporter is `../c27-conflict-enum/Fixture.lean`.
Each run makes a fresh private store and workspace copy, starts a loopback
loaded/hot daemon with one planner, executes the same `enum-refresh` request,
records the reply, journal timings and parent/child RSS/private peaks, then
stops its own daemon. It removes production URL/token/footprint overrides
from the child's environment. Nothing is sent to production.

Run production-copy jobs one at a time; run the memory-heavy statement gate
after measurements. Compare complete replies, complete `.mochi-flags` tables,
and unchanged objects/log SHA256s. Do not add component times from separate
profiled runs, count `queue_ms` as FIFO waiting, or count boot as request time.
See `coord/C27-R-refresh-planterms.md` and its machine evidence for the exact
binaries, inputs, results and remaining scope.


The cold flags follow-up is [C27-R-refresh-coldflags](../../../coord/C27-R-refresh-coldflags.md). `cold_flags_check`
compares the original and byte-array/hash loaders on valid concurrent edits,
duplicate objects/records, missing objects, undecodable frames and every byte
truncation of a small store (errors, flags, checkpoint encoding and record log).
The unconditional `loadRowsHashB_eq` additionally covers all internal state
fields, errors, byte strings and row ordering. Run:

```sh
cd tools/diag/c27-refresh-profile
LEAN_NUM_THREADS=6 nice lake build cold_flags_check
.lake/build/bin/cold_flags_check
```

After building the daemon, `python3 check_cold_calls.py ../../../spec/.lake/build/bin/mochid` verifies both cold-loader shell callers and the linked byte-array/hash replay chain.
