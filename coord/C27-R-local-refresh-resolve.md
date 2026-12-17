# C27-R-local-refresh-resolve

Owner: codex-loaded-reads. P2 owns local land and the shared
Shell.LocalLandRead, Foot.LocalLandPrepared and Shell.FootRead producers.
This change consumes them unchanged. Its new reader, plan equivalences and
Main dispatch apply to local refresh and resolve; no daemon implementation changes.

## The expensive local adapter

Main.agentMapped previously built a cold flat prefix from the bare reader,
then passed prov=false, no flags and an empty key cache into the planner.
Refresh and resolve do not inspect that flat prefix:
refresh_table_irrelevant and resolve_table_irrelevant prove this by reduction.
A native trace enters flatRows before the planner and remains in
objOps / opRdBase / rdDiskLazy.

The new adapter skips that unused table and shares P2's fused compact reader,
numeric text index and key metadata between the existing exact cold flags
checker and the complete plan. rootReader shares expanded tree operations
between current and historical roots. The head memo and tip reader surround
the complete request, including its outer conflict/recovery checks, so those
checks share the inner planner's reads. File reconstruction still uses the
existing per-key reader. The compatibility route also skips the unused flat
table. MOCHI_LOCAL_RR=0 restores the previous route for differential testing.

The existing local-land provenance selector is extended to these two
commands: canonical Mochi/Cove clone origins select its hot contract, unknown
origins retain history; MOCHI_HOT=0/1 retains its existing meaning. The origin
is an operational provenance assertion, not a proof of Twin.

## Forced whole-command measurements

The controls and loaded oracle are locally built source-head 1611 binaries;
the final client is source head 1636, after integrating the concurrent project-identity wiring. These are
laptop-copy measurements, not published-box timings.
A fresh mochi clone --full supplied 3,222 records
and 153 MB of objects. Normal Mochi commands on a private setup copy created a
3,656-file refresh fixture with a real unlanded README edit, and a 3,657-file
two-author resolve fixture with real nonempty merged content. Setup stopped
and reaped its daemon before any local measurement.

Every arm starts from the same frozen canonical store and workspace, without
a footprint or flags cache. Local copies are never served. Process completion
forces all planning, replies and writes; external GNU time measures wall time,
CPU and kernel peak RSS. An address/RSS backstop prevents an unbounded run.
Every refresh has a complete backup and recursive comparison afterward.

| Operation | Previous cold local | Prepared cold local | Client peak RSS | Loaded daemon RPC |
|---|---:|---:|---:|---:|
| refresh | >360 s, capped | 152.667 s | 8.664 GiB | 25.264 s |
| resolve | >180 s, capped | 148.667 s | 5.179 GiB | 31.088 s |

The capped originals are lower bounds, not completed timings. The extended
refresh control used 357.48 CPU seconds before its 360-second cap.
The initial prepared candidate took 209.875/126.714 s; sharing the head/tip
reader across the complete request reduced those to 117.978/102.079 s.
After integrating the concurrent project-identity wiring at1636, the repeat
completed in152.667/148.667s. The table uses that final build. All individual
runs, CPU times and binary/input hashes are retained in the evidence JSON.
The prepared commands still have a substantial latency and
memory gap to a resident daemon.

The daemon references use a separate copy, --hot --no-mapped
--plan-in-process; boot (92.752/99.744 s) is excluded. Daemon client peaks are
187,588/188,152 KiB. The parent's request peaks are sampled separately:
7,135,768/7,414,164 KiB. These are different quantities from local-client RSS.

Both complete local/daemon comparisons print **mismatches 0**: exits, stdout,
stderr, objects/log, all workspace files and modes, and events with timestamps
removed. Refresh preserves the real unlanded edit; resolve appends exactly the
expected change, resolves both requested items and preserves the merged file.

Fixture workspaces record the setup loopback URL. The first daemon comparison
correctly refused a different loopback URL before RPC; that refusal is excluded.
Comparisons now use the explicit same-project override after verifying the
identical input hashes. The fixture setup initially passed the unrecognized
daemon flag --mapped and actually booted loaded mode; its metadata contains
that explicit correction. Mapped daemon runs use --footprint, loaded runs
--no-mapped.

## Proof and validation

LocalRefreshResolve.coldPreparedPlan_reference_eq relates the actual prepared
entry, including its cold flags producer, to the previous cold client plan.
It covers the whole Plan (batch, reply and retries), not just one projection.

Its premises are the existing collision contracts, successful load, invariant,
written mapped tables, exact text-index certificate, and Twin when hot
provenance is asserted. coldRows_sound derives the flags TabOK contract.
No new axiom, trust entry, native decision, external implementation, existing
theorem-statement edit or Spec-definition change is introduced.

There are thirteen new equalities/soundness lemmas, all checked with only
propext, Classical.choice and Quot.sound. The final head-1628 full audit preserves
10,305 existing theorem statements and 173 Spec definitions, with exact meanings.
All 896 pre-existing Mochi module bodies are byte-identical to the reference.
Text gate: zero. TCB inventory: 94 entries / 123 files.

The permanent regression is tools/fuzz/regress/local_refresh_resolve_tables.sh.
It compares the previous and prepared routes in one freshly built binary on
17 small private fixtures: refresh/resolve, conflicts, removed/recreated paths,
stale reads, binary and cached-empty sides, bad bases/IDs, multiple heads,
unknown origins, both provenance overrides, and retry. It checks complete
replies, canonical bytes, workspace bytes/modes and timestamp-normalized events,
and requires the native cold text-index route to have run.

tools/diag/c27-local-refresh-resolve/measure.py prepares and runs full fixtures;
check.py is the small differential; compare.py compares completed full arms.
All use private copies and standard-library Python. The board records final
build, integration, mandatory regression and publication evidence.

The socket-activated crash test still matched the old human log format and
falsely reported acknowledged change 2 missing. Its assertion now uses the
complete JSON history, following the existing daemon crash test: every
acknowledgement must be landed, the count is N+1, landed IDs are unique, and
acknowledgements remain unique. The repaired 60-edit test passes with 65 kills;
the separate 60-edit daemon test passes with 8 kills and 6 quiet-point checks.

Remaining cold-client allocation work is tracked by C27-R-local-refresh-resolve-memory.

Final head1628 gates: native/default builds, exact statement/meaning audit,
text0, TCB94/123, board layout, 17-case differential, both full comparisons,
remote/retry/limits, socket and daemon crash60, and agent workflow pass.
Mandatory fuzzer: 11 pass, 3 documented expected failures, 0 unexpected.
The final client hash matches the integrated full-clone measurements exactly.
The loaded oracle remains the frozen1611 daemon; the new server build includes
the upstream project-identity endpoint. Full outputs remain byte-identical.

Functional change1633 was stale only against tests1630 in Main. A backed-up
refresh integrated that change at1636; the accompanying resolve acknowledges
L1633. No file/tree/field conflict occurred, and all pure reader/proof sources
are byte-identical through that integration.

Head1636 integration gates pass again: mandatory11/3expected/0unexpected,
cross-project, remote, retry, limits, socket crash60, daemon crash60 (12 kills,
6 quiet checks), agent workflow, text0, TCB94/123 and board validation.
The integrated client hash is a11326385083281f97ed8aef5bd1e01aab36a0523014970a21ddf974c10a42ae.
