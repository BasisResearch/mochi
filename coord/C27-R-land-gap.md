# C27-R-land-profile: explain the production/copy gap

The earlier comparison omitted the expensive work. The profiler passed change795's
450 internal `f/inode` read keys as workspace filenames. Snapshot construction
discarded them. Its26–48s reply timings therefore omitted the naming of450 reads
in both the JSON response and the landing event. It also timed only the reply,
used main804, supplied an empty extra callback and reconstructed a land although
795's recorded intent resolvesL778. Those timings remain valid equality
microbenchmarks for that reduced-read workload. They do not measure the original
RPC; the earlier report and JSON now explicitly correct this.

Restoring all450 ordered keys reproduces a slow land on the copy with **one
planning child and zero replans**. No11-child load experiment is needed to explain
this comparison. Historical production concurrency may still contribute, but it
is not required for the reproduced cost.

## Full RPC control

These are native executables rebuilt on Vibux from the unmodified published804
archive and head843. They are not the published box binaries. Both run the same
encoded request, on fresh copies of the exact store prefix794, base793, with
`--hot`, pool1, an1800s deadline and an8192MiB private-memory cap.

| Software | Reconstructed operation | Server plan | Complete HTTP |
| --- | --- | ---: | ---: |
| Published804 source | land | 1,200.239s | 1,201.098s |
| Head843 source | land | 17.818s | 18.750s |
| Published804 source | resolveL778 | 35.776s | 36.705s |
| Head843 source | resolveL778 | 27.636s | 28.877s |

Each accepts clean change795. Each candidate has exactly the original change id,
dependencies, agent,450 ordered reads and the complete2,590-edit/text payload.
Only the deliberate intent retag differs from the original object. The two land
arms have **byte-identical complete replies, objects and log**; so do the two
resolve arms. These comparisons print `mismatches 0`.

The slow804 child used1,192.16 sampled CPU seconds during1,200.239s of planning,
with zero major faults. Its journal says `concurrent=1`, `gen=0`, `replanned=0`.
`queue_ms` overlaps speculative planning; it must not be added to `plan_ms` as a
separate wait. This is CPU work, rather than a20-minute queue or lazy-clock result.
Loaded-parent peak was4,655,796KiB and child peak5,037,644KiB. The843 land peaks
were4,634,508/5,076,408KiB respectively. These include the loaded reference and
fork-shared pages; they are neither summed physical memory nor an under1GiB claim.

The804→843 change includes intervening optimizations, notably indexed tree naming
and the memo planner's cached report path. It is **not** the isolated effect of
the patch below. The current843 ordinary land already takes the fast route.

The original production RPCs and journal windows for08:43/12:55ET were unavailable
on this machine: no production SSH identity was configured. The example is an
explicit-read reconstruction, not an attribution of795 to either historical
request. Original graph, facts, policy and pending metadata are unavailable. The
same-snapshot full replay establishes the missing-work mechanism without guessing
those historical generations, retry status or concurrent mix.

## Remaining server bug and fix

The linked legacy landing reply still called the original `reportJ` and
`landEvents`. Each calls `showKey → Api.pathOf → Repo.files` for every read: at
least900 tree enumerations for this450-read JSON landing. In804 the enumeration
itself also used the reference flattener. The edited resolve reply already used
the cached report helpers, explaining the large command-path difference.

The later `Hot/ReportPaths` substitutions arrive after the legacy callers have
compiled. Importing that module earlier would introduce a cycle through
`ResolveS → LandHB`. My831 indexed declaration reply consequently also retained
the old report calls. The ELF, not merely the source's presence of fast helpers,
confirms this.

The fix adds `ReportEarly` helpers immediately after the existing report/event
definitions in `Impl/Agent/Cli.lean`. They bind `Repo.files` once per report/event,
preserving first-match lookup, missing/malformed keys, last-path fallback, field
order and duplicates. Equality compiler substitutions are installed before the
reply callers compile. Existing definitions and theorem statements are untouched;
no P6 path-enumeration, ItemsC or replan-memo definition is rewritten. This covers
early legacy/local and retry/cold compatibility callers as well as later code.

An isolated native comparison freezes head843 before/after only this helper block:

| Forced legacy planner on804/795 | Before | After |
| --- | ---: | ---: |
| Complete raw Plan plus encoding | 116.634s | 22.054s |
| Outer repair guard plus encoding | 4.008s | 4.288s |
| Process peak, including loaded reference | 5,186,476KiB | 5,190,396KiB |

The raw planner is **5.29× faster (81.09% less time)**. Both complete278,673-byte
raw Plans match SHA256
`5dddd6864c6fb6c1da57879621fcd9ee0f21ddaccdb62afda3ee467fe7954972`.
The1,308-byte guarded Plans also match. Replaying these added files against later main804 would introduce directory-tree
conflicts, so this separate native comparison ends in a guard refusal; it is not
presented as a successful RPC. Store loading and input reconstruction are outside the phase.
The timers force the full encodings before reading the second monotonic clock.

## Proofs and validation

`ReportEarly.showWith_eq`, `staleWith_eq` and `reportWith_eq` establish the cached
helpers' exact values. `reportJ_eq_early` and `landEvents_eq_early` are unconditional
whole-function equalities used by the compiler. Only `propext`,
`Classical.choice` and `Quot.sound` occur; there are no new model assumptions,
axioms or foreign primitives. Removing only the new helper block reconstructs
the original843 Cli source byte for byte. No other existing Mochi core file is
edited. This is a source-preservation audit, not a claim to have rerun the
full-tree semantic statement exporter.

Refreshed through Mochi from843 to861, preserving peer changes. On861: default
515-job build, native954-job build, profiler637-job build,42-command daemon
differential, local/remote/P4 retries,60-edit crash recovery and limits tests all
pass. The crash round used62 attempts and3 daemon kills, with no missing or
duplicate acknowledged landing. Text checking over spec/machine/tools/viewer
reports0; TCB remains74 entries/92 files; the235-item board check passes. The
linked-call test passes for the fix and intentionally fails for frozen843.

Reproduction: `tools/diag/c27-land-gap/README.md`. Binary/input hashes, full
journal rows, per-process samples' maxima and exact comparisons are recorded in
`coord/C27-R-land-gap-evidence.json`. Heavy work used private copies; production
operations were ordinary workspace status/refresh/landing requests only.

Final publication refresh:861→874 changed only five peer board items. Every
gated Mochi core module, entrypoint, TCB file and integration script retains its
861 hash. The source patch and measured frozen binaries are unchanged.
