# C27-R-land-profile: cache the past's write sets for declaration spans

The largest remaining landing-reply term in this reconstruction is declaration
reads. Its used-file span thunks repeatedly compute `d.writes` for every past
change and group each writer's edits again for each requested file.

`Hot/SpanCached.lean` retains one hash set of writes and one lazy `groupEdits`
per past change. Each file tests those sets and forces only the groups it needs.
The existing order of changes and operations is preserved. A writer which no
requested file needs remains ungrouped.

`spanOps_eq`, `spanTabCached_eq`, and `spanTabF_eq_cached` prove equality to the
existing operations and entire span table. There are no history, unique-id,
cache-validity, or hash-injectivity assumptions. Their only axioms are
`propext`, `Classical.choice`, and `Quot.sound`. The compiler replacement is
imported before the landing reply is compiled. Existing definitions and theorem
statements remain unchanged. P6's path/report work and tests' `itemsC` are untouched.

## Fixture and limits

The private root-store clone contains the production log through805. Its log is
trimmed to the frame ending at804 (44,093 bytes); all objects are retained, as
`Agent.storePrefix` requires because objects can have existed before submission.
Nothing is written back to production by the profiler.

The core sources in workspace `land-profile` (base805) match the published804
source archive except `BuildInfo.lean`. The published archive's SHA256 is
`cd82f4259a09e11e64dc4079339500eebe813a0993f9a21c7ccd3cb583025059`.
This is a locally rebuilt native profiler, not the deployed box binary.

The raw RPC is unavailable. `landcost` reconstructs change795 (agent
`kraken-land7`, deps793) using its canonical change-view files (1,523 files,
19,806,272 bytes), regenerates header imports, and retains the stored change's
read set for the snapshot. Original direct request reads and client metadata
are unavailable. A unique profiling agent/intent bypasses already-landed retry
recognition. The reconstructed landing conflicts with seven keys on804.
This profiles the core landing phases; it does not replay the original RPC,
its outer admission guards or `itemsC` callback. It does not reproduce or claim
to explain all of production's reported760 seconds.

All clocks use `IO.monoMsNow`, with result traversal/output forced before the
second clock read. Store loading and reconstructing the input are setup phases.
The first target805 probe was quick;795 is the case used below.

## Measurements

Initial795 decomposition on this laptop:

| Term | Forced wall time |
| --- | ---: |
| Snapshot and merge | 6.976 s |
| Whole reply | 48.577 s |
| Declaration reads (separate probe) | 26.579 s |
| Declaration parsing | 1.441 s |
| Written-declaration and use selection | 0.025 s |
| Used-file spans | 17.132 s |
| Report hunks | 3.262 s |
| Report fields and events (P6's area) | 15.173 s |

A finer probe of60 used-file span preparations measured13.227 s in the actual
span thunks, versus0.018 s selecting ops from a shared grouped past,
0.118 s placing serial orders,0.086 s checking forward edges and0.010 s
using the prepared spans. This ruled out serial placement and forward-edge
checking as the main cost.

Controlled native before/after (only `SpanCached` and its import changed):

| Term | Before | After |
| --- | ---: | ---: |
| Whole reply | 51.678 s | 37.529 s |
|60 requested-file span thunks, separate probe | 13.227 s | 0.310 s |
| Entire profiler, including setup | 113.93 s | 101.62 s |
| Process peak RSS, including loaded reference state | 5,024,548 KiB | 5,024,160 KiB |

The whole reply is27.4% faster; the requested-file thunks are42.7 times faster.
Their shared table construction is now0.257 s, paid once. The complete
234,113-byte action encodings match exactly (SHA256
`1ba1e06686f2a9821b8d5b0b9995b32659070af3bdf7041add22ed1fe101111e`).
This peak includes a roughly4.8 GiB loaded-state reference; it is not an
isolated daemon request-memory measurement or an under1 GiB claim.

Validation before refresh: `nice lake build`511 jobs; native client/server
build923 jobs; `no_sorry_text`0; TCB check74 entries/92 files. All four
integration suites pass: daemon-mode remote differential (42 commands),
local/remote/P4 retries, daemon crash recovery (60 edits,62 attempts), and
child memory/time plus in-process time limits. A source audit against804
finds no existing core declaration edits after excluding BuildInfo and the
single new import. No full-tree semantic statement-gate claim is made from
that byte audit.

The first refresh refused the pending board append without changing the
workspace's805 base. The record was preserved separately and the base board
restored through `mochi show` on the private805 clone. The second refresh
succeeded to actual head817, keeping the code edits. The task record was then
added to the refreshed board, preserving peer records. Final head817 checks
pass: default build511 jobs, native build926 jobs, text0, TCB74/92, no existing
core source declaration changes, and all four integration suites again
(remote42 commands, retries, crash60 edits/61 attempts, limits). Workspace
status before landing lists only the eight intended files, no removals and
no base conflicts.

## Reproduction

Build in `spec/` with `LEAN_NUM_THREADS=6 nice lake build landcost`.
Use a private store whose log is pinned through804, plus the full cloned log
for targets newer than that prefix:

```
.lake/build/bin/landcost STORE 795 phases FULL_STORE OUT.actions
.lake/build/bin/landcost STORE 795 replyparts FULL_STORE
.lake/build/bin/landcost STORE 795 declparts FULL_STORE
.lake/build/bin/landcost STORE 795 spanparts FULL_STORE
```

`OUT.actions` is the complete deterministic encoding of the snapshot/merge
and reply actions for byte-for-byte comparison across binaries. The other
modes isolate reply pieces. The profiler does not modify its input store.
