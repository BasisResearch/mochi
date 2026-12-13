# C27-R-land-profile: remove repeated work from landing declaration reads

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
are unavailable. **Correction (stage3):** the earlier driver passed the stored
internal read keys as workspace filenames. Snapshot construction discarded them,
so the old timings below have zero explicit read keys, rather than the original
450. Their equality checks remain valid for that reduced-read microbenchmark.
The corrected driver restores names and checks the complete key list. See
`C27-R-land-gap.md` for full RPC measurements. A unique profiling agent/intent
bypasses already-landed retry recognition. The reconstructed landing conflicts with seven keys on804.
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

## Landing receipt

Source and evidence landed as819 with clean engine flags. Concurrent818
changed the daemon startup selector, so819 also reported declaration-stale
`main`. After reviewing818's new selector and two axiom-free policy proofs,
the workspace was refreshed to820 and received that source. The span-cache
source is unchanged (SHA256
`534dbac781e27db11328f4c2420498cd07604a5ff033f23f5f6322e6fb8fb524`).

Receipt correction:817 was Mochi's automatic empty `merge heads` change
before the first refresh refused the board append. That refusal left the
workspace base805 unchanged, but did not imply that the head join was absent.
No source files were copied between workspaces.

Final820 validation passes: default build511 jobs, native build926 jobs,
text0, TCB74 entries/92 files, and all four integration suites (remote42
commands, local/remote/P4 retries, crash60 edits/65 attempts, limits). An
attempted `resolve L819` from820 was refused as unknown, with no change.
The current conflicts JSON confirms no L819 item. The declaration-staleness
warning was in the reply; the engine flags were clean. The normal receipt
landing from820 records the review and these corrections, with only
board/document/result edits and no implementation change. Unrelated historical
open items remain owned by their agents.

## Continuation after deployment 821: wire the indexed declaration reader

Lead confirmed819 deployed in build821, then requested the next largest cost.
The workspace refreshed normally from820 to823, receiving821's fast tree
flatten/read-path work. The controlled comparison below uses those core
sources, locally rebuilt, with the same pinned804 state and reconstructed795
input described above. It is not a timing of the deployed server binary or an
exact replay of the original803-second request.

The existing `declReadsIndexed_eq` compiler equality is imported too late to
change the already compiled `landReplyOfOV` body. Native C confirms that body
still calls `declReadsV`. The old reader scans touched/written lists and indexes
a declaration list repeatedly, despite an already proved indexed reader.

`Hot/LandDeclIndex.lean` adds `landDeclReads`, an opaque call to the indexed
reader, and `landReplyOfOVI`, the same reply with that reader. The new
`landDeclReads_eq` and `landReplyOfOV_eq_I` are unconditional equalities, checked
with only `propext`, `Classical.choice`, and `Quot.sound`. The import in
`Hot/LandHB.lean` installs the whole-reply compiler equality before the handler
is compiled. No old declaration body or statement changes. The opaque reader
call preserves one shared span table across all declarations.

`C27LandReadsBaseline.lean` is a test-only call site importing `DeclReadsV`
alone. Its native C calls the original reader even when the profiler imports
the indexed reader later. The `readers` mode compares complete read lists with
a fresh span table per arm (two table constructions confirmed in native C):

| Reader | Forced time | Reads |
| --- | ---: | ---: |
| Original compiled reader |15.827 s |2,336 |
| Indexed reader |8.672 s |2,336 |

The complete lists match: `mismatches 0`. This removes7.155 s (45.2%) from the
measured reader. The earlier direct-reader profiler did **not** import
`DeclReadsIndex`; its `declReadsV` timing was also the original reader. This
continuation adds the explicit import and retained native baseline, rather than
inferring which implementation ran from its source name.

To reproduce the reader comparison with the landed harness:

```sh
cd spec
LEAN_NUM_THREADS=6 nice lake build landcost
.lake/build/bin/landcost STORE 795 readers FULL_SOURCE_STORE
.lake/build/bin/landcost STORE 795 replycompare FULL_SOURCE_STORE /tmp/actions.bin
```

`STORE` is the private root store pinned through804; `FULL_SOURCE_STORE` is
needed only when the target object is absent from that prefix. `replycompare`
times the retained original reply, the indexed reply, and the original again,
forcing all three outputs before each clock read. It compares the complete
encoded snapshot-plus-reply action lists and writes the indexed encoding and
an `.before` encoding only when explicitly requested. The original reply helper
has a reflexive equality proof and imports no indexed-reply compiler equality.

Same-process whole-reply comparison (original → indexed → original):

| Reply | Forced wall time |
| --- | ---: |
| Original compiled reader |48.106 s |
| Indexed reader |26.016 s |
| Original compiled reader, repeated |45.959 s |

The indexed reply is43.4% faster than the faster original run. These are
shared-laptop measurements, with variable system load; they do not establish a
new production803-second end-to-end time. All three complete234,113-byte
snapshot-plus-reply action encodings match, `mismatches 0`, SHA256
`1ba1e06686f2a9821b8d5b0b9995b32659070af3bdf7041add22ed1fe101111e`.
The independent archived pre-fix executable produces the same bytes too.
The full three-reply process takes262.24 s including119.921 s loading the
reference state; peak RSS4,964,628 KiB (4.73 GiB) includes that loaded reference.
It is not an isolated daemon request-memory measurement.

The pre-fix native C calls `landReplyOfOV`; its body calls `declReadsV`.
The new `LandHB` native C calls `landReplyOfOVI`, whose opaque reader calls
`declReadsIndexed`. The test helper still calls the original symbols. This
checks the actual compiled call sites as well as the kernel equalities.

Final validation after a normal refresh823→826 (including upstream824): default
build514 jobs, native client/server build931 jobs, text0, TCB74 entries/92
files. All four integration suites pass again: daemon remote42 commands,
local/remote/P4 retries, crash recovery60 edits/62 attempts/4 daemon kills with
one original-change retry and six quiet-point checks, and child/in-process
limits. The588 previously present core modules remain byte-identical after
removing the single new `LandHB` import; the819 span-cache source is unchanged.
Upstream824 adds linear replay/shared compatibility loading and does not edit
the declaration-reader or reply bodies used in the isolated comparison. The
profile remains explicitly the pre-refresh823/821 implementation comparison.

The earlier receipt-only land attempt during deployment returned HTTP502 and
left the local base820 unchanged. Its corrections are carried in this
continuation. The source819 had already landed clean and is deployed821; no
L819 conflict exists, and no old or unrelated conflict IDs were resolved.

The indexed-reader source landed as831. Concurrent827 split the board into
`coord/tasks/<ID>.json` and changed `Cli.isBoard` to recognize those paths.
The831 workspace status was clean; a normal refresh then moved it to832.
The own task record is carried into `coord/tasks/C27-R-land-profile.json`,
preserving the new board order. The old whole-board file stays removed.
The runtime/profiler sources are byte-identical to831.

The831 landing was stale on827's `isBoard` implementation change. That change
retains the old board path and accepts the new per-item JSON paths, with no
protected theorem/spec change. The follow-up reviews it and explicitly rereads
the file when acknowledging onlyL831. Shared dropped-file itemF1518033 covers
board edits from824,825,829 and831; it is left for the board migration owner
after all those records are preserved. This worker restores only its own item
and does not acknowledge the peer edits.

After832, the default514-job build and native931-job build pass again, as do
all four integration suites (remote42, retries, crash60 edits/63 attempts,
limits), text0 and TCB74/92. The229 per-item board files pass the layout
check. The follow-up contains only the own per-item board record and these
receipt documents; the optimization and profiler sources remain identical
to831. Only the current own stale flagL831 is named in the acknowledgement.
