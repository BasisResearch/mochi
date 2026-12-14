# Request scale screen

Owner: codex-s4p2, board `C27-R-request-scale`. This is a diagnostic for two
immutable histories, not a claim that two different projects prove a complexity
exponent. Gates owns the separate cold boot replay regression.

The first pair uses the same frozen head1099 native image, loaded mode
(`--no-mapped --hot`), one planning slot, six Lean threads, nice increment10,
and one request at a time on private loopback copies. Boot is measured separately
and excluded from every request. Production has1100 landings, Cove16894: the
comparison threshold is15.358181818x. Object bytes differ by only2.126x. The
original fixtures are never modified; the benchmark copies objects and log into
a new output directory before launching the daemon.

From the Mochi workspace root (OUT must not exist):

```sh
python3 ws/s4-scale/tools/diag/c27-request-scale/bench.py \
  --bin .worker/c27-scale/bin \
  --fixture .worker/c27-scale/prod \
  --out .worker/c27-scale/prod-baseline
python3 ws/s4-scale/tools/diag/c27-request-scale/bench.py \
  --bin .worker/c27-scale/bin \
  --fixture /data/home/kirancodes/c27s4/cove \
  --out .worker/c27-scale/cove-baseline
python3 ws/s4-scale/tools/diag/c27-request-scale/rank.py \
  .worker/c27-scale/prod-baseline/report.json \
  .worker/c27-scale/cove-baseline/report.json \
  .worker/c27-scale/fixtures.json .worker/c27-scale/ranking.json
```

The small landing creates the same1056-byte,32-line text file in each project.
The big landing creates the same251230-byte,2590-line text file. Neither changes
Lean source. The stale workspace preserves one independent local addition while
refreshing over both landings. This is an everyday end-to-end CLI comparison:
checkout/file counts and the projects' existing flags differ, so request inputs
and output sizes accompany timings. A suspected superlinear term must be checked
with a native profile and/or prefixes from the same history before assigning its
complexity or implementing a fix.

`show` reads the identical small text file; `diff` is the CLI's numeric
`show CHANGE` rendering of the same big landing. This client has no standalone
`diff` verb. Plain `clone URL DIR` is the full-history clone in this source;
`--head` is a different checkpoint operation. Full clone must reproduce both
canonical store files byte for byte (SHA256 checked). Status, log, show, diff
and conflicts run three times. The ranking uses their medians and retains cold
and warm individual samples. Writes and clone initially run once; confirm the
worst candidate separately before attributing an optimization.

Every operation retains stdout/stderr, exact exit, output length/hash, wall time,
client CPU, daemon journal and sampled counters of only owned processes. Native
process CPU and thread runnable delay are sampled every250ms; final child
counters are lower bounds because a child can exit between polls. Thread
counters can also disappear when a request thread exits; use retained CPU ticks
and the journal rather than treating a low sampled wait as an exact zero.
Shared fork RSS is not summed. The immutable seed hashes are checked again
after the complete run. Failures persist partial evidence and terminate only
the owned daemon group; they are never ranked as successful fast requests.

## Clone client and native oracle

`clone_profile.py CLIENT STORE NEW_OUT [--perf]` serves only the exact empty-store
pull response on an owned loopback port, streams canonical objects/log bytes,
runs the unmodified native client, records per-process CPU/peak RSS and compares
all resulting store bytes literally. It excludes native daemon response
construction; use the first matrix for whole-request timings.

`lake build clone_scale_check` in this directory builds the independent original
body/native oracle. Run `.lake/build/bin/clone_scale_check` for4675 cases, and
`.lake/build/bin/clone_scale_check store STORE` for either full archive without
expanding the batch bytes into lists. `check_calls.py WORKSPACE` checks both the
shipping call chain and the old/new native oracle routes. The old hash and
validator remain separate compiled calls; a proof alias cannot make this oracle
compare the new implementation with itself.
