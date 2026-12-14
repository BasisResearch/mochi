# Small-land P4 preparation

Build in `spec/` with `LEAN_NUM_THREADS=6 nice lake build mochi mochid
smalllandprofile leanfacts`. Heavy copy runs are serial under
`/tmp/c27s4-footcheck.lock`. Production receives no benchmark landings.

```
smalllandprofile check
smalllandprofile PRIVATE_SEED /tmp/small-p4 capture
smalllandprofile PRIVATE_SEED /tmp/small-rank rank
smalllandprofile PRIVATE_SEED /tmp/small-p4-split p4
smalllandprofile PRIVATE_SEED /tmp/small-p4-pairs p4-pairs
smalllandprofile PRIVATE_SEED /tmp/small-p4-plans p4-plans
smalllandprofile PRIVATE_SEED /tmp/small-whole whole
python3 tools/diag/c27-small-p4/check_calls.py MOCHID SMALLLANDPROFILE
```

The seed is an immutable full-history production copy, including its exact
flags table. `capture` generates one README-line edit on its decoded head.
Boot, flags replay and workspace construction are setup, outside the clocks.
These are generated requests and local source rebuilds, not journal captures
or published box binaries.

The shipping comparator retains each array rendering in a per-side thunk.
If the texts differ, the old list-byte fallback is derived from that exact
cached result; it does not flatten the line graph a second time.

`rank` follows the ordinary clean-base hot `runLandU` branch, including the
prepared P4 preflight and the P4 call inside `landChecked`. It retains the
loaded inputs, tree memo and preflight result through opaque IO references
read after the clocks. Its separate intervals change sharing and allocation;
do not add them to predict complete RPC latency. `whole` forces the current
`ReplanViewsLoaded.guardedU` packet, rather than the earlier planner.

`p4` splits live-directory preparation, path selection and the original graph
comparison. `p4-pairs` alternates retained literal original/new/new/original
complete P4 calls on the same state. Complete output file paths, bytes and
the ordered dropped-proof list must agree. The original comparison, step and
run have separate definitions proved equal to the old ones, with no compiler
rewrite targeting those reference symbols.

`check` includes 20,901 P4 cases: arbitrary bytes, embedded newlines, duplicate
and reordered IDs, absent versus empty line lists, missing texts/inodes,
invalid bases and malformed/duplicate path lists. Four complete cases actually
replace a contested theorem proof; an assertion prevents vacuous fallback
coverage. Together with the earlier read/tree/own-file checks it makes 244,378
comparisons. The linked checker verifies both shipping callers, the native
array byte comparison and the independent original comparator. Require the
unpatched daemon to fail the new shipping check.

For complete HTTP comparisons use the existing
`../c27-land-gap/replay.py` with frozen control/candidate executables, the
same seed/request/flags, one planner child and fresh output directories.
Run reversed pairs after all own builds stop. Require fresh clean receipts,
zero replans and byte-identical complete reply, objects, log and flags files.
Keep every timing and individual process RSS peak, including noisy arms.

`p4-plans` compares complete encoded current planner packets on one retained
state in original/new/new/original order. Only the prepared P4 reader varies;
ordinary P4 inside `landChecked` uses the optimized implementation in both
arms. Tree views are prepared before these clocks. This narrow experiment
isolates one real planner input without claiming to reproduce the entire
unpatched daemon. Require identical complete packet bytes and retain all
intervals. It supplements the complete HTTP table when startup/host variation
obscures the isolated comparison.
