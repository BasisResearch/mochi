# C27-R-concurrency planner replay (Linux)

This replays nine copies of the official CLI workspace-new request saved in
`request.hex`. It loads a **production copy**, plans with the existing
`wsNewOnBT`, and executes the existing server actions in FIFO order. Serial mode
starts and awaits one planning task at a time; parallel mode starts all nine
before consuming them in FIFO order. The validator is the equality-proved
`Mochi.Remote.ParallelPlan.recheck`.

The fixture needs protocol 3 and a store with one main head. Unsupported inputs
fail. Both modes freeze request times to `1000 + request index`. This keeps audit
events comparable. HTTP decoding/transport is outside the timed section. These
requests have no store batch; this is not a benchmark of nine writing resolves.

From the workspace root:

```sh
cd spec
env LEAN_NUM_THREADS=6 nice lake build Mochi.Remote.ParallelPlan mochiFs mochiMmap
cd ../tools/diag/concurrency-bench
env LEAN_NUM_THREADS=6 nice lake build concurrencybench
python3 replay.py --seed /path/to/production-copy --mode serial --out /tmp/c27-serial
python3 replay.py --seed /path/to/production-copy --mode parallel --out /tmp/c27-parallel
```

Each output directory must be new. The helper copies only objects/log into it,
samples only its own child process, and checks those files' hashes after the
run. It never runs a daemon or contacts production. Compare `reply_sha256`,
`body_sha256`, `events_sha256` and `before` in the two result files; all must
match. `bench.log` records each FIFO reply-ready time and the complete round
time, including post-loop runtime bookkeeping. Sampling and boot are outside those rounds.

The measured example in `coord/C27-R-concurrency.md` used source 642 and a
change-653 copy. Later source may have different performance. Peak memory here
includes the old loaded state; it is not the mapped-reader memory result.
