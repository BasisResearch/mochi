# C27-R: cold local refresh and resolve

Both commands meet the requested bars on the production-sized clone with a
fresh footprint and no daemon serving the local store. The current1737build
includes P2's landed shared readers and this P7 consumer patch. One separately
matched pair per operation on that build completed uncapped with exit0:

| Operation | Local s | Ready loaded daemon s | Ratio | Max local GiB | Mismatches |
|---|---:|---:|---:|---:|---:|
| resolve | 65.872 | 58.118 | 1.133x | 1.643 | 0 |
| refresh | 74.432 | 41.128 | 1.810x | 1.091 | 0 |

These are copy measurements using self-built binaries, not production-server
latencies or a published-client claim. They are one current-head validation
pair, not five1737pairs. The earlier five alternating matched pairs used the
immutable1721selected consumer candidate, before the later public reader work:

| Operation | Local median s | Daemon median s | Worst of5pairs | Max local GiB | Mismatches |
|---|---:|---:|---:|---:|---:|
| resolve | 73.156 | 51.001 | 1.713x | 1.630 | 0 |
| refresh | 69.739 | 45.916 | 1.826x | 1.092 | 0 |

All ten earlier complete comparisons and both current comparisons have0
mismatches; all24arms finished uncapped with exit0. An additional rebuilt1733
check also passed (resolve1.158x/1.632GiB; refresh1.271x/1.083GiB). Raw samples,
hashes, load averages, daemon boot/request metadata and prior experiments
remain in the evidence JSON. Slow samples are retained. Older25-31s daemon
references are not matched controls for these series.

## Largest cost and implementation

A completed native GDB resolve profile of preceding client33595 took about104s:
input work25.75s, shared preparation11.17s, and global cold flags23.70s
(root10.76s, other keys8.98s, stale rows3.94s). Reply/certification was15.58s
inclusive of its callback; selected-item calls were3.67/4.06s. These overlapping
phase boundaries are not additive. The23.70s global flag term was the largest
remaining owned planning phase.

The new resolve consumer constructs only the cold rows named by the request,
reading only those landings' write keys. It retains the original lazy fallback
when selection or admission declines. File conflicts and metadata are filtered
before reconstruction; dropped metadata is deferred until a wanted inode is
gone, and stale-write metadata is skipped for changes with no reads. Reply
construction explicitly calls the existing byte-array declaration skip after
its proof is imported. The earlier compiled NativeThin caller did not gain
that later compiler rewrite automatically.

Refresh joins each file's base/target history once, retains only its two
line-ID lists, and shares flattening for identical versions. Both consumers
use P2/P5's existing bounded readers. Shared reader producers and the hot-land
branch are untouched. P2 retains those producers; P7 owns these consumers.

## Proofs and assumptions

`LocalRRSelected.prepared_cold_eq` proves the entire new plan equal to the
original cold client plan. `SelectedColdRows.cold_sound` proves exactly the
named-row projection and separately derives global canonical `TabOK` from the
original invariant and checked main order. It never claims that partial rows
are globally `TabOK`. `LocalResolveProjection.acts_eq` unconditionally preserves
the complete resolve action stream, including appended candidate rows.

`LocalRefreshPair.material_eq`/`tables_exact` prove paired historical file
observations; `LocalRRPair.prepare_eq` is unconditional equality to P2's shared
preparation. `LocalResolveSparse.items_eq`/`callback_eq`,
`LocalResolveReply.landCertified_eq`, and `ColdRowsAnc.rows_eq` retain the old
item, callback, reply/certificate and row behavior under their stated original
contracts. Compact tree readers have observational equality, not an asserted
`Rd.Agrees` certificate.

The capstone keeps `NoCollisionF`, `NoCollisionR`, successful load, `Inv`,
written mapped tables, `TextIndexWritten`, the existing conditional known-origin
`Twin`, and the non-land premise. Producer validity and canonical flag soundness
are derived, not additional assumptions. All new proofs use only `propext`,
`Classical.choice` and `Quot.sound`. No new trusted entry, axiom, foreign code,
existing theorem-statement change or spec-definition change is introduced.

## Measurement and gates

The full frozen1611production prefix has3222records, about153MB of objects and
3656/3657checked-out files. The resolve fixture has real nonempty Alice/Bob
edits and merged working text. Each local arm starts with a fresh global
footprint. Both arms use the same immutable client; the loaded daemon runs
`--no-mapped --hot --plan-in-process`. Its boot is recorded separately and
excluded from request time. Monotonic whole-CLI wall time and GNUtime force
all work; local native RSS has a2GiB watchdog. Both fleet locks serialize runs.

Comparisons cover canonical objects/log, command/reply/exit, every workspace
file byte and mode, and events excluding timestamps. Existing
`tools/diag/c27-local-refresh-resolve/measure.py` and `compare.py` reproduce
both arms. Alternate their order for repeated pairs. Artifacts:
`/tmp/c27-local-mem2-head1737-selected-pilot` and
`/tmp/c27-local-mem2-head1721-selected-five`.

Current1737client SHA256:
`dd1bff89f2df1ee7f73dd3577a3a7e6e98509c45083bdc72ac042e1ebadb8179`.
Loaded daemon SHA256:
`6fcd96868a391b97db9a35ab984a5ac2c02efb3538da1d90e6f6ba126d4039cf`.
Generated C confirms that `LocalRRPair.prepare` calls P2's
`LocalLand.fusedDataKeys` after the new imports; it retains P7's bounded
`TreeQueryFast` consumer. All17incoming public Lean files were kept for the1737validation. The
subsequent1742refresh adds only unreferenced workspace-view helpers and
mapped diagnostic probes; existing local refresh/resolve bodies are unchanged.
The timed binary remains the recorded1737build; publication is rebased to1742.

Native1779/default823and all current gates pass:18mandatory regressions pass,
1documented textgate failure remains expected,0unexpected;17small complete
CLI cases have0mismatches; loaded/mapped head-view, cross-project, socket/serve,
retry, limits, both60-edit crash suites and workflow pass. `no_sorry_text` is0;
TCB is94entries/124files; all400board items pass. The audit against pristine1733
protects10908existing theorem statements and173spec definitions, with both
changed lists empty and exact comparison. P7 adds65theorems;48other new public
theorems arrived at head (113combined). Thirty informational dependency
fingerprints change through the proved refinements; these are not changed
statements. The incoming P2board file needed canonical JSON formatting;
parsed data was asserted identical and its successful board retry is recorded.
P5 published the same normalization in1740. Our duplicate local format delta
was restored to its verified exact base bytes, then the canonical owner
content arrived through Mochi refresh. No P2task content change is included.

The official `workspace new --from ... --base head` carried16paths into the
1733carrier; subsequent refresh to1737kept all12P7source hashes, report updates
and P7TCB notes while merging incoming content. All changes traveled through
Mochi. Every refresh has a full backup and full recursive diff, including
unsuccessful attempts. Publication uses the current head and preserves all
other owners' reader, mapped-mode and workflow work.

Final publication refresh1737to1742succeeded after removing that redundant
format-only edit. Every P7file was preserved; the full backup diff was
inspected. Incremental1742native/defaultbuilds,17completeCLIcases(0mismatches),
loaded/mapped head-view, no_sorry_text0, TCB/board and statement audit allpass.
The audit retains10908oldtheorem statements/173spec definitions unchanged.
The evidence keeps timed1737andpublication1742binary hashes separate.
