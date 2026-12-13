# Shared refresh conflict paths

Run against an immutable **private copy** of production through main 804.
The driver reads its objects/log and extracts the actual main prefixes at
699, 705, 704 and 804 in memory. An individual change's dependency snapshot
would miss conflicts introduced by concurrent landings.

```
env LEAN_NUM_THREADS=6 nice lake build conflict_names_check clean_refresh_fixture
/usr/bin/time -v nice .lake/build/bin/conflict_names_check /absolute/private/head804
```

Expect `mismatches 0`. The reference is the old `conflictFilesH ++
conflictFilesLenientH` expression and historical tree-path loop. None of
these oracle functions has a new compiler substitution. Each report timing
includes its own complete computation; each tree-name timing includes
`treeConflicts` on both sides. State loading is timed separately. Inputs
cross an IO reference between repetitions. The dirty main prefixes exercise
the lenient paths and historical names; 804 exercises the clean branch.

Check actual linked entry points, rather than the presence of fast symbols:

```
python3 check_calls.py /path/to/mochid
```

It requires the refresh entry points to call the shared variant, both shared
variants to use the combined conflict helper, and that helper to contain
exactly one `Repo.files` call. The supplied-files conflict check has none.

For a full HTTP comparison, export a clean full checkout and run the two
binaries sequentially, each in a fresh output directory:

```
.lake/build/bin/clean_refresh_fixture /absolute/private/head804 /absolute/new-fixture
python3 replay.py /absolute/old-mochid /absolute/private/head804 /absolute/new-fixture /absolute/mochi /absolute/new-old-results
python3 replay.py /absolute/new-mochid /absolute/private/head804 /absolute/new-fixture /absolute/mochi /absolute/new-new-results
```

The script copies only objects/log into a private store, clears remote/token
environment overrides, starts one loopback planner, and refreshes its own
client copy. It records the reply, daemon timings and sampled parent/child
RSS and private-memory maxima. It terminates only the daemon it started.
It refuses to reuse an output directory. Compare the two `reply.json` files
and retain separate boot, plan and client-wall durations.
