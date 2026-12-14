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

## Remaining refresh terms (C27-R-refresh-remaining)

`refresh_rows_hash_profile STORE` decomposes the current byte-array/hash cold
loader, including separate tree and line cleanliness checks. Its IO boundaries
change sharing and retention, so its phase totals are diagnostic and are not
added to the daemon's HTTP measurements.

`tree_reports_check [STORE]` compares the indexed lenient tree and tree-conflict
list against the original function bodies, including arbitrary malformed op
sets, duplicate ids, self references, cycles, orphan parents and clashing names.
The original bodies have separate names so the public csimp replacements cannot
turn the native differential into two calls to the new code. With a store, it
also compares the complete head's lists in both execution orders.

```sh
LEAN_NUM_THREADS=6 nice lake build tree_reports_check refresh_rows_hash_profile
.lake/build/bin/tree_reports_check /path/to/private/production-copy
python3 check_tree_calls.py ../../../spec/.lake/build/bin/mochid
```

See `coord/C27-R-refresh-remaining.md` for the ranked profile, matched HTTP
replay, proof assumptions and gate results.


## Certified dependency merges (C27-R-refresh-snapshot)

`shared_join_check` compares native shared-history joins against a separately
named original merge body. It covers valid left snapshots with arbitrary
right op lists and inconsistent right indexes. It also compares original and
new complete cold-loader signatures on corrupt/truncated inputs and duplicate,
concurrent and multi-dependency tapes. Certificates are erased propositions.

```sh
LEAN_NUM_THREADS=6 nice lake build shared_join_check
.lake/build/bin/shared_join_check
```

See `coord/C27-R-refresh-snapshot.md` for the source ranking, exact whole-loader
equality and matched production-copy HTTP evidence.

`refresh_land_profile STORE` repeats the baseline cold replay diagnostic with
separate dependency-map/head-update and single/multi-dependency timings. It
intentionally calls the original FState.landMap, to reproduce the ranking
which selected SharedJoin; it does not time the certified candidate.
`check_shared_calls.py BINARY` verifies the linked certified loader, both shell
callers, dependency merge chain and original merge fallback.


C27-R-refresh-tail (claim977): `refresh_rows_shared_profile STORE` decomposes
the certified971 loader, carrying erased `SnapsHave` proofs; the older hash/land
profiles deliberately retain the original merges. `refresh_rows_tree_profile`
adds the certified per-inode placement cache. These IO boundaries change sharing:
use them to rank terms, and use the isolated HTTP replay for timing claims.
`tree_cache_check` compares14000 arbitrary/malformed tree-cache transitions and
428 complete loader/error cases, including reordered/shrunk/non-prefix histories,
changed pasts, duplicate IDs/deps, clashing locations, removes and missing parents.
`check_tree_cache_calls.py ELF` checks the new cold-loader and cache call path,
including exact history equality and original placement fallback; it must refuse
the pre-cache baseline. `coord/C27-R-refresh-tail.md` records exact copy/gates.


C27-R-refresh-peak: `BootOnceCheck.lean`/`boot_once_check` compares the one-pass
boot snapshot, seed rows and fast/recovered protocol continuations against the
old functions. `check_boot_once_calls.py ELF` verifies one shared loader call
and the bootstrap/recovery cache handoffs. `PeakReplay.py` uses the immutable804
production copy and records per-phase parent/child RSS, HWM and private memory
in `memory.jsonl` plus summary; `--warm-flags PATH` starts with a valid cache.
`HotSuites.py WORKSPACE NEW_OUT` runs all four original integration bodies with
only their root/bin setup redirected to an isolated wrapper forcing serve
`--hot`. Original scripts/binaries remain untouched; ordinary suites are a
separate gate. Explicitly build `mochi mochid` before either suite (`lake build`
alone only builds default library targets).
