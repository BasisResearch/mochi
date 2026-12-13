# Reproduce the landing comparison with its complete read set

Use a private store cloned through Mochi, never production as scratch. The
historical example is change795, base793, on the prefix through794. It has
2,590 edits and450 stored read keys. Its stored intent ends in `resolve L778`.
The original RPC was not retained: these are explicit-read reconstructions,
with a unique intent so retry recognition does not bypass the measured work.
Facts, policy and pending metadata are absent. The `stored` modes omit the
unavailable original import graph; other modes explicitly regenerate it.

Build in `spec/` with `env LEAN_NUM_THREADS=6 nice lake build landcost mochi mochid`.
Prepare a fresh prefix, keeping every original object and the exact log frames:

```sh
python3 tools/diag/c27-land-gap/fixture.py prefix ARCHIVE NEW_PREFIX 794
```

From `spec/`, capture both command variants and the original snapshot object:

```sh
.lake/build/bin/landcost ARCHIVE 795 capture-land-stored ARCHIVE /tmp/kraken795
.lake/build/bin/landcost NEW_PREFIX 795 flags ARCHIVE /tmp/kraken794.flags
```

The first command writes `.request.bin` (land), `.resolve.bin` (resolveL778)
and `.original.cobj`. All450 stored keys are converted to paths through the
base tree, then mapped back with the native proved read-key function; a
different ordered key list aborts. Passing stored `f/inode` keys directly as
request filenames was the old profiler's bug and silently lost those reads.
The second command prepares an exact flags table separately from RPC timing.

Run a complete loopback RPC from the repository root:

```sh
python3 tools/diag/c27-land-gap/replay.py MOCHID NEW_PREFIX \
  /tmp/kraken795.request.bin NEW_RESULTS --pool 1
python3 tools/diag/c27-land-gap/replay.py MOCHID NEW_PREFIX \
  /tmp/kraken795.resolve.bin NEW_RESOLVE_RESULTS --pool 1 \
  --flags /tmp/kraken794.flags
python3 tools/diag/c27-land-gap/fixture.py verify \
  /tmp/kraken795.original.cobj NEW_PREFIX NEW_RESULTS
```

`replay.py` creates a fresh store, binds loopback, pins the pool/caps and removes
remote/token environment overrides. It records binary, request and store
hashes, the complete forced HTTP response, receipts, journal phases and
separate parent/child CPU and peak RSS/private memory. It terminates only its
own process group, including on failure. HTTP200 alone does not count as a
landing: inspect `receipt`, `landed_or_retry`, the resulting store and journal.
Sampled child CPU can miss its final quarter second. RSS includes fork-shared
pages and must not be summed as physical memory. Boot is recorded separately.

`fixture.py verify` compares change id, dependencies, the ordered read list,
agent and the complete encoded edits/texts. Only the deliberate intent retag
is excluded. The native daemon independently validates the store and codecs.

For the big/small comparison, build `replancheck` in the same pinned source
checkout. Its `capture` command requires a production prefix from before the
per-item board split. It generates `A.bin` by appending one README line to the
head's workspace, with no explicit reads. `B.bin` is an unused second workload.
Convert only A's JSON flag so the RPC harness can verify a structured receipt:

```sh
replancheck capture NEW_PREFIX NEW_SMALL_INPUTS
python3 tools/diag/c27-land-gap/fixture.py json-land \
  NEW_SMALL_INPUTS/A.bin NEW_SMALL_REQUEST
python3 tools/diag/c27-land-gap/replay.py MOCHID NEW_PREFIX \
  NEW_SMALL_REQUEST NEW_SMALL_RESULTS --pool 1
```

Run big and small serially on fresh copies of the same prefix and the same
binary, then repeat in reverse order. Compare journal `plan_ms` and complete
HTTP wall time separately from boot. Inspect both receipts and appended
objects; a refusal or historical retry is not a fresh-landing comparison.

For a controlled legacy-planner comparison, freeze a before/after native
`landcost` built from the same source except the early report substitution:

```sh
BEFORE PREFIX804 795 whole-land-stored ARCHIVE /tmp/before
AFTER  PREFIX804 795 whole-land-stored ARCHIVE /tmp/after
cmp /tmp/before.raw.plan /tmp/after.raw.plan
cmp /tmp/before.guard.plan /tmp/after.guard.plan
```

Both timers force complete Plan encodings. The raw Plan and the outer tree
guard are separate: on804 this older-base reconstruction would introduce directory-tree conflicts
and is refused by the guard, which must not be presented as a successful landing. The `memo`
suffix uses the deployed memo-planner family; the `mt` suffix publishes the
inputs to a dedicated Lean task before computing. Setup remains separate.

Finally check the actual linked caller:

```sh
python3 tools/diag/c27-land-gap/check_calls.py MOCHID
```

The source843 binary intentionally fails this check; the fix passes. A fast
function merely appearing in an ELF is insufficient. Full evidence and scope
limits are in `coord/C27-R-land-gap.md`.
