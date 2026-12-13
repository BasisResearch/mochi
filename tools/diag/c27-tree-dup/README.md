# Change 699 reproduction and proposed tree admission policy

The server policy is proved in `spec/Mochi/Remote/TreeGate.lean` and wired in
`spec/Mochid.lean`. `Policy.lean` is the earlier review model; it is not imported
by the daemon. See `coord/C27-R-tree-dup.md` for the approved policy and results.

## Three local CLI controls

From the workspace root:

```
python3 tools/diag/c27-tree-dup/repro.py /tmp/NEW-DIRECTORY --mochi /absolute/path/to/mochi
```

The output directory must not exist. The script creates private local stores,
uses no remote URL, and records every command and reply. It checks the copied
files/old-base failure against unchanged-old-base and fresh-head controls.
Expected output ends with `mismatches 0`; the copied-old-base case intentionally
leaves its private test store conflicted. It does not use production.

## Native production-copy trace and policy proof

From `tools/diag/c27-tree-dup/trace`:

```
env LEAN_NUM_THREADS=6 nice lake build tree_dup_trace
env LEAN_NUM_THREADS=6 nice lake env lean Policy.lean
nice -n 10 .lake/build/bin/tree_dup_trace /absolute/path/to/PRIVATE-RAW-PRODUCTION-COPY
```

The native trace is read-only. It loads raw `.mochi/objects` and `.mochi/log`,
replays through change 699, reconstructs its compact object using base 694 and
its own checkout, compares every encoded byte, prints the 15 equal-content
collisions, and measures flatten/incremental replay costs. The input copy must
contain changes through 699. Do not point this diagnostic at production files.

The captured history through 702 prints `rebuilt699Equal=true`,
`beforeTreeClean=true afterTreeClean=false`, and 15 `bytesEqual=true` rows.
The first exploratory trace rebuilt the correct edit payload but reordered the
reads; the final trace preserves the original read order and compares the
entire compact encoding exactly. Both logs are retained in the private evidence.

`Policy.lean` has seven kernel-checked lemmas and nine reduction checks. All
seven use only `propext`. It proves no-effect rejection and exact Plan equality
on permitted inputs; it deliberately does not assert global equality to the
old permissive planner. It is not imported by the daemon.

The measured trace used the cached source-691 build. All eight runtime source
modules named in `coord/C27-R-tree-dup-evidence.json` are byte-identical at 706;
all Mochi modules match except the unrelated P7b diagnostic driver. The same
Trace/Policy source bytes are provided here. Build with at most six threads.

## Inspect repair 705 without a loaded line environment

Build `tree_dup_objects` in the same trace package, then run it on a private
raw copy containing 705/707. It uses the existing array object/frame codecs,
reads dependency headers and raw tree edits, and prints creation/removal
counts, the old parents removed by 705, and the old inode keys carrying the
dropped 702/703 edits. It performs no writes to the supplied copy.

## Exact699 guard and HTTP replay

Build the private fixture preparer from this directory's `trace` package:

```
env LEAN_NUM_THREADS=6 nice lake build tree_dup_replay699
nice .lake/build/bin/tree_dup_replay699 /absolute/path/to/PRIVATE-RAW-PRODUCTION-COPY /absolute/path/to/NEW-OUTPUT
```

The source must contain699 and is read-only. The preparer refuses an existing
output directory, checks the exact persisted batch through the real guard,
and writes pre699 raw prefixes plus the own699 workspace bytes into the new
output. It must print `mismatches 0`.

From the repository root, after building `mochi mochid`:

```
env LEAN_NUM_THREADS=6 nice python3 tools/diag/c27-tree-dup/guard_replay.py /absolute/path/to/NEW-OUTPUT --mochi spec/.lake/build/bin/mochi --mochid spec/.lake/build/bin/mochid
```

This starts and stops only its own loopback daemon on the private copy. It
requires both land and resolve to refuse the699 workspace, name all15 paths,
request refresh, and leave objects/log/WAL/events/workspace unchanged. It then
checks that an ordinary fresh-main landing passes. JSON records timings,
checks and sampled peak summed RSS of this daemon and its descendants.

The full HTTP workspace replay also runs the existing resolve planner before
its batch can reach the guard; cold flags-table construction and that planner
can dominate this check. The exact persisted-batch replay above directly tests
the new admission policy on699. `guard_replay.py --normal-only` runs only the
ordinary landing on a prepared private copy. Use production's `--hot` mode
(the script supplies it), and do not count an existing resource-cap refusal
as a successful tree-guard refusal.

## Small HTTP regression in both modes

```
env LEAN_NUM_THREADS=6 nice python3 tools/diag/c27-tree-dup/guard_small_test.py /absolute/path/to/NEW-OUTPUT
```

Sixteen commands cover daemon and legacy one-shot transports: both land and
resolve refuse15 duplicate paths with identical store/WAL/event/workspace
hashes, then a normal fresh-head resolve passes. This uses only private tiny
stores and loopback servers and must print `mismatches 0`.
