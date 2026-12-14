# Loaded resolve on a private production copy

Build from `spec/` with `env LEAN_NUM_THREADS=6 nice lake build mochi mochid resolveprofile`.
Use a private store obtained through Mochi, updated to the chosen head; never
use production as scratch. Keep the object and log identities with the evidence.

The driver reads the store without changing it. It chooses the last open
landing and every open file item, uses the displayed head bytes as its private
resolution, and regenerates the import graph. Facts, policy and pending reads
are absent. This is a synthetic head resolution, not a captured production RPC.
It refuses a fixture with no open items. Output paths must be outside the store.

```sh
spec/.lake/build/bin/resolveprofile check
spec/.lake/build/bin/resolveprofile STORE /tmp/resolve-input capture
spec/.lake/build/bin/resolveprofile STORE /tmp/resolve-parts parts /tmp/resolve-input.flags
spec/.lake/build/bin/resolveprofile STORE /tmp/resolve-selection validate-parts /tmp/resolve-input.flags
```

The optional flags file must name the exact log length/hash and main length.
Its cold historical replay and workspace/request preparation are setup; phase
timers consume the complete encoded or enumerated result before reading the
ending monotonic clock. `check` compares the retained, proved reference body
with the selected planner, including complete actions and retained memo packets,
retry recognition with empty/retained memos, both output formats, unknown and
duplicate IDs, malformed/moved bases and invalid workspace directories.

For end-to-end measurements use the existing forced RPC harness, serially:

```sh
python3 tools/diag/c27-land-gap/replay.py BEFORE_MOCHID STORE \
  /tmp/resolve-input.request.bin /tmp/resolve-before \
  --flags /tmp/resolve-input.flags --pool 1
python3 tools/diag/c27-land-gap/replay.py AFTER_MOCHID STORE \
  /tmp/resolve-input.request.bin /tmp/resolve-after \
  --flags /tmp/resolve-input.flags --pool 1
```

Each run reflinks only data into a fresh private store, uses a loopback loaded
daemon, waits for the entire HTTP response, records wall time, journal planning
time and sampled parent/child RSS, and cleans up its own process group. Boot
is separate. Require a clean successful receipt closing the named items;
HTTP 200 alone is insufficient. Compare `reply-0.bin`, `.mochi/objects` and
`.mochi/log` byte for byte. Repeat in reverse order. Fork-shared RSS must not
be summed as physical memory. No Git commands or comparisons are involved.

The head965 fixture, source/build provenance and results are recorded in
`coord/C27-R-resolve-profile.md` and its evidence JSON.
