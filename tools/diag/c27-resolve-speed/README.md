# Resolve on an immutable production-history copy

Build with `env LEAN_NUM_THREADS=6 nice lake build mochi mochid resolveprofile`.
Freeze the baseline ELFs before editing; freeze the optimized ELFs after the
proof and native gates. These are local rebuilt binaries, not published clients.
Obtain HISTORY through Mochi clone/pull. All benchmark mutations use loopback.
Never point the replay or fixture commands at production.

Create a real conflict and capture the native client's request:

```sh
flock /tmp/mochi-footcheck.lock python3 tools/diag/c27-resolve-speed/fixture.py \
  BEFORE_MOCHI BEFORE_MOCHID HISTORY NEW_FIXTURE --source-head HEAD \
  --flags CHECKED_PREFIX_FLAGS
```

The fixture copies only objects/log into NEW_FIXTURE/store, then uses real
workspace-new, land and refresh commands. Alice and Bob edit the same nonempty
probe file; the resolver writes both sides. It requests every actually open ID,
including any pre-existing stale landing. The resolve POST is captured by a
private server which returns 503 without forwarding it. The checked flags file
is optional; its provenance/validation stays the daemon's existing contract.

Profile the captured request, without changing the store:

```sh
spec/.lake/build/bin/resolveprofile NEW_FIXTURE/store /tmp/parts parts \
  NEW_FIXTURE/store/.mochi-flags NEW_FIXTURE/resolve.request.bin
spec/.lake/build/bin/resolveprofile NEW_FIXTURE/store /tmp/context callback-parts \
  NEW_FIXTURE/store/.mochi-flags NEW_FIXTURE/resolve.request.bin
spec/.lake/build/bin/resolveprofile check
```

Run large native jobs serially under the shared lock. Timed phases consume their
complete output before the ending clock. The reply phase uses the current
`ReplanReplyFast` caller; its callback is included, so do not add it twice.
Load/flags, workspace preparation and boot are setup. The extra callback-context
phases are attribution probes, not an additive full-RPC profile.

Five pairs use the exact frozen request, flags and objects/log in alternating
before/after, after/before order. Every arm gets a fresh private data copy, the
normal forked loaded/hot planner, one planning slot and the 600 s cap. The clock
waits for the complete HTTP body. The harness requires a clean receipt closing
all requested IDs, exact complete reply/store/flags bytes, no replan and one
concurrent request. It retains complete evidence and append bytes while pruning
redundant full data copies. No source files move between workspaces.

```sh
flock /tmp/mochi-footcheck.lock python3 tools/diag/c27-resolve-speed/pairs.py \
  BEFORE_MOCHID AFTER_MOCHID NEW_FIXTURE/store NEW_FIXTURE/resolve.request.bin \
  NEW_FIXTURE/store/.mochi-flags NEW_FIXTURE/request-meta.json NEW_RESULTS \
  --source-head HEAD
```

For the mapped regression use `tools/diag/c27-land-whole-rank/replay-timestamps.py`
with `--mode mapped --hard-ms 600000 --wait-flags --no-private-sample`. Require
`result.json` to say `ok: true`, clean exit0 and all IDs closed; HTTP200 alone can
be a cap refusal. Compare its complete reply, objects/log and flags to a loaded
arm. A refused old arm must preserve the seed's durable bytes. Keep all refusals
in evidence; do not normalize them into a successful result or claim the full
Cove matrix is green from this focused check.
