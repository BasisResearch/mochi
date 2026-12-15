# Cove refresh array checks

The [report](../../../coord/C27-R-cove-everyday.md) and
[evidence](../../../coord/C27-R-cove-everyday-evidence.json) record the timings,
memory, exact inputs, theorem audit and complete output comparisons.

Build and run the native reference/candidate checks, from this directory:

```sh
nice env LEAN_NUM_THREADS=6 lake build snapshot_check
nice .lake/build/bin/snapshot_check
```

Expected: `snapshot seeds 6; native cases 2016; mismatches 0`.
The snapshot reference calls the original `snapOn`, so the new
`landStoreOnK` compiler substitution cannot rewrite both test arms to the same
implementation. Changed-file checks compare the new array implementation to
the old caches. Fixtures include concurrent file edits, occupied tree paths,
missing text, missing snapshots, duplicate workspace paths and invalid paths.
The integration/fuzzer gates separately test the complete refresh action list
and retention of uncommitted edits.

The existing seven-command end-to-end harness accepts a full cloned Cove
fixture, two frozen native binaries and a new private output directory:

```sh
python3 ../c27-cove-dogfood/bench.py \
  --bin /absolute/path/to/frozen/bin \
  --fixture /absolute/path/to/full-cove-clone \
  --out /absolute/path/to/new-private-output \
  --samples 3 --mode loaded
```

Run each arm serially, with six Lean threads, after own builds and audits have
finished. The harness copies the fixture store and binds its own loopback
daemon. Its landings and refreshes write only that copy. It backs up and fully
diffs each refreshed workspace, verifies the retained uncommitted edit, and
records client RSS plus sampled daemon-group PSS without summing fork RSS.
Compare complete response hashes, objects/log bytes, workspace user files and
base markers. Distinct loopback URLs give distinct remote/status-cache metadata.

For a same-head control, remove only the new import lines in
`Hot/RefreshOpen.lean` and `Hot/RefreshR.lean` and the two new modules
`Hot/RefreshSnapshotArray.lean` and `Hot/RefreshFilesArray.lean` in an isolated
build copy. All other source must be identical. Share only immutable Lean cache
outputs; copy mutable build metadata independently. Freeze both binaries before
timing. The recorded final ABBA uses the same encoded request against four fresh
private stores through `../c27-land-whole-rank/replay-timestamps.py` with pool 1
and a 3,222 MiB child cap. The raw request and seed hashes are in the evidence.
