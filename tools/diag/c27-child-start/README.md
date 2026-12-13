# Measure boot and planner-child startup separately

`probe.py BINARY SEED OUT` copies the seed's objects/log, prepares the flags
table, starts a real daemon at a fresh loopback port with pool 8, then sends one
command. It never contacts production. `OUT` must be new. Use the same seed,
kept table and CLI for a before/after pair:

```sh
python3 probe.py BINARY SEED OUT --hard-ms 15000 --kept TABLE
```

The default `conflicts` command deliberately reaches its short planning cap.
This measures startup without waiting for the whole conflicts computation.
`--command land --hard-ms 180000` instead creates a workspace, edits README.md
and lands it on the copy. `--command refresh` creates and refreshes a workspace.
The helper saves the journal, command outputs, process timestamps, sampled RSS
and before/after store hashes. It stops only its own daemon process group.

Read `boot_ready_ms`, each command's `after_exec_ms`, and each child's
`after_client_ms` separately. A child start measured from **daemon** start
includes boot and any idle or earlier-request time. Client command start is
earlier than server admission: it also includes client serialization/transport.
The journal's `gate_ms`, `rows_ms`, `prep_ms`, `plan_ms` and queue/wait fields
provide the server-side split. `--idle-ms` can add a controlled idle gap.
The sampler uses Linux `CLOCK_BOOTTIME`, matching `/proc/PID/stat` start ticks;
`CLOCK_MONOTONIC` can have a different origin after a host suspension.

Flags preparation is measured separately. `--kept TABLE` reuses a table; the
daemon still checks its log prefix. `--cold-flags` measures the missing-table
path. A warm-table boot comparison must use the same kept table in both runs.

For native CPU attribution, build `trace/` with Lake and run:

```sh
trace/.lake/build/bin/childstarttrace SEED check list
trace/.lake/build/bin/childstarttrace SEED check array
```

Repeat with `frames` and `load`. Each fresh process times input conversion and
one existing list or proved array implementation on a dedicated task. It prints
the result as well as the time. Run one at a time. These isolated component
times include releasing temporary results and are not additive daemon phases.

Compare two successful landing probes with:

```sh
python3 compare.py BASELINE FINAL --json comparison.json
```

It requires the same initial store and successful commands, then compares
objects/log bytes, both printed replies, every workspace file and state metadata,
and ordered audit events with only their `ts` field removed. Each workspace
remote URL is checked against its own test daemon (the ephemeral ports differ). A successful comparison prints `mismatches 0`.
