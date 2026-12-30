# Trusted computing base

Everything executable in `spec/` is either the spec or proved equal or
refining to it, except the functions listed here. The shell that talks to the
operating system is unverified. Entries have no logic of their own except the
few decisions `runProc` and `main` make, listed in their rows. The crash
model (`spec/Mochi/Crash/`, T10) covers every command: the shell only
performs the system calls the proved protocol asks for. When the L/syscall work
lands, these entries go.

Pinned implicit merge publication uses `Foot/RequiredMerge.lean`. Actual
head/frontier trees determine whether `spec/pinned` is present; a request
cannot turn the policy off with empty metadata. Local mapped/loaded/fallback,
both daemon workers and one-shot HTTP check before effects. Head checkout,
refresh, claim/release and low-level merge-heads require a version-2 receipt
bound to all current heads. Direct merge/publishing snapshot and legacy
head-based land/resolve refuse in pinned stores because a head-only check
cannot certify arbitrary edits. Numbered land/resolve keep their old gates.
`pinned_eq`, `required_eq` and `readRefusal_eq` connect mapped observations to
the existing loaded state under `Rd.Agrees` and its invariant. `guard_eq_old`,
`guard_checked`, `admitted_eq_old` and `requestGuard_eq_old` preserve the old
plan when admitted; refusal has no batch or server actions. Old statements
and Spec definitions are unchanged; only standard Lean axioms are used.
Mapped policy detection uses `RequiredMergeQuery.queryRefusal_eq`: the
existing tree-query projection preserves the live `spec/pinned` observation
without expanding raw predecessor lists in the parent. It requires the same
load/invariant/reader/key-cache contracts as that projection, and makes no
`Rd.Agrees` claim for the projected reader itself.

The existing trusted client/checker shell now includes
`tools/checked_merge.py` (`checked_refresh.py` is its compatibility entry).
It builds the read-only joined view and independently checked numbered
baseline, extracts real LeanFacts nodes, and compares with the baseline AND
each current parent's nodes. Exact empty type, Spec, approved and meaning
deltas are required. The receipt records these verdicts and ordered head IDs;
the daemon validates its schema/verdicts and exact current frontier before
WAL, audit or workspace actions. Filesystem observations, faithful execution
of Lake/LeanFacts, transport and the receipt producer remain trusted shell
assumptions. The daemon does not elaborate Lean or authenticate a maliciously
forged receipt; this admission closes accidental raw-client bypasses, not
adversarial protocol forgery. A bare optional head witness cannot admit a
merge. New clients require capability 2 from servers before sending any
potential head-merging command, including internal retry checkouts. No new
native primitive or axiom is introduced.
`tools/site/mochid/head-view.py` selects a real numbered deployment revision
from the clone's actual landed graph and the box's schema-2 statement verdicts.
A sole head is allowed unless its latest verdict is red. With several heads,
only a completed green verdict for that exact numbered source qualifies; a green merged view cannot certify its largest parent's
snapshot. Missing eligible revisions, wrong checkout markers and conflicts
refuse. The helper never requests a head or merged-view checkout, and checks
the selected numbered base before returning its exact BuildInfo stamp.
`deploy-from-mochi.sh` requires its matching helper, preserves build failures
and verifies the compiled client stamp before installation. An explicit
`MOCHI_DEPLOY_REVISION` pin must independently meet the same sole-head or green
numbered-revision policy; it never bypasses a verdict or selects another ID.
Authenticated box
verdict provenance and subprocess/filesystem adequacy remain ordinary trusted
deployment I/O. No planner, Spec definition, theorem or axiom changes.

The existing statement checker checks each immutable numbered frontier head,
without constructing a merged view. Per-head greens keep the saved whole-main
baseline unchanged; only a successful still-sole snapshot advances it. A
wall-clock timer kills only its own spawned command group and publishes a
failed timeout verdict. Partial-head greens cannot be recovered as whole-main
baselines. Numbered checkout provenance, subprocess/filesystem execution and
deadline delivery remain trusted shell I/O; no native or Lean changes.

The box's `auto_checked_merge.py` is additional orchestration in this same
trusted checker shell. It reads the existing authenticated verdict history,
selects a green numbered common ancestor, and builds/checks each numbered
parent with the real kernel comparator. Separate head verdicts cannot advance
the main checker's baseline. If numbered history is unavailable, it verifies
the existing durable green nodes/declarations hashes and compares those nodes
with the common ancestor before accepting that numbered reference. Missing
declarations, nonempty deltas or corrupt/missing green data refuse; legacy
successes and self-comparisons cannot create an anchor. An observed/checked
numbered green is retained with its hash across public-history truncation.
It then invokes the mandatory joined checker
with extra frontier/verdict restrictions and the complete joined regression
gate. Latest red, missing or incomplete verdicts refuse, including a red
published during testing. The server's existing exact-frontier receipt guard
rejects a racing landing before commit. This introduces no native primitive,
Lean axiom or change to existing statements; verdict-file provenance and
faithful subprocess/filesystem execution remain trusted I/O. Its systemd
timer is a separate bounded `fleet.slice` worker and has no daemon restart action.

Mapped refresh logs its selected query, tree-advance or indexed entry.
`tools/refresh_snapshots_test.sh` requires both selected-entry markers as well
as complete output parity, so a selector ignored by the runtime cannot make
the control comparison pass. Existing planner contracts and trusted entries
are unchanged.

Mapped multi-head workspace views use `Foot/MergedReader.lean`,
`Foot/MergedWire.lean` and `Foot/MergedCached.lean`. `merge_facts` and
`readMergedCheckout_eq` retain the
reference synthetic merge's ordered snapshots, side files and marker, while
constructing each key only when read. `reply_eq` and `ws_sound` preserve the
batch, server event and complete HTTP bytes, with the original collision
fallback. Premises are the existing load, state invariant and `Rd.Agrees`.
The cached wrapper reuses `SnapshotJoinMemo.reader_eq` under the existing
`KeyCache.Valid` contract, without changing the shared snapshot reader.
Equal ID sets do not determine snapshot order: `Counterexample.different`
checks this in the kernel; `canon_ordered_unique` proves uniqueness for equal
ordered IDs. The reply stays inside the existing bounded workspace attempt.
No trusted entry or axiom is added. `tools/view_merged_test.sh` checks complete
text/JSON replies, differing head/frontier order, files, modes, refusals and
unchanged store bytes.

Mapped refresh uses `Foot/MappedRefreshQueries.lean` before canonical head
memoization. `plan_eq` preserves the entire previous guarded plan, including
replies, filesystem actions and batches; `run_loaded` identifies it with the
loaded planner. The canonical source remains separate from the past-safe tree
query reader: shortened predecessor lists are not claimed to satisfy
`Rd.Agrees`. `table_exact` and `tables_exact` transfer file observations to
P6b's published/retreated tables, preserving its fallback. `prepare_eq`
justifies the existing per-file and text producers. Premises are the existing
successful load, state invariant, source read agreement, key-cache validity
and flat-table certificate. No trusted entry or axiom is added.
`tools/refresh_snapshots_test.sh` compares complete replies and workspace file
bytes, modes and symlinks with the query reader disabled/enabled in both
readers, at head and at a historical base with a nonempty edit/read marker
and intervening executable-mode changes.

Refresh checkout and conflict scans share `Foot/RefreshHeadDocs.lean`'s exact
preview-document table. `doc_eq`, `view_eq`, `conflictFiles_eq` and
`conflictFilesLenient_eq` hold for arbitrary readers; `view_tab_eq` connects
the same algorithm to the existing `HeadDocs.docs_eq` and
`UFlatRetry.view_eq` contracts. Its synthetic head-as-snapshot adapter is
used only for document queries, with no `Rd.Agrees` claim; action metadata
and conflicted-side provenance retain the original reader.
`LocalRefreshViews.readResultMemo_eq` is unconditional equality of the
complete old action list. Its compiler bridge precedes the consuming
functions. Local edits are part of the preview, not silently replaced with
a historical checkout. No trusted primitive or additional axiom is added.

Resolve item enumeration uses `Hot/LiveConflicts.lean`: `listed_eq` preserves
numeric inode order, removes duplicates and applies the original strict bound
for arbitrary lists. `bound_eq`, `from_eq` and `conflicts_eq` retain the exact
old conflict list, including the conflicted-tree fallback. Loaded resolve's
`ResolveContext.conflicts_eq_live` and mapped reads' `conflictsFast_eq_live`
install these equalities before their callers compile. `Foot/ResolveSelected.lean`
filters requested IDs before constructing mapped items; `items_eq` proves the
same filtered old list, and `validate_filter`, `extra_eq`, `callback_eq` and
`acts_eq` preserve the first unknown-ID error and every action of the old
resolve planner. All these new equalities are unconditional: arbitrary readers,
row tables, duplicate IDs and malformed inputs retain their old behavior. No
state agreement, new axiom, admission shortcut or trusted entry is added.
`prepared_eq_Q` supplies the same selected landing rows from the existing
cached write sets and ancestor queries. `ReportRd.staleF_eq_early` preserves
the entire stale-witness list while rejecting already-seen changes before
scanning their writes.
Mapped report JSON, text and events use `Foot/ReplyPaths.lean`, reusing the
existing `showKeyQ` renderer with one live-file listing per rendering call.
`showKeyCached_eq`, `staleJ_eq_paths`, `reportJ_eq_paths`, `reportLines_eq_paths` and
`landEvents_eq_paths` are unconditional whole-function equalities. They retain
every displayed key and event, including the old invalid-tree fallback.
`Foot/ResolveSnapshots.lean` extends the existing compact historical key reader
to resolve. `planResolveSnapshots_eq` and `planResolveSnapshots_sound` use the
unchanged loaded-state invariant, mapped-reader agreement, valid key cache and
flat-table certificate. They establish equality to the previous planner and
the same guarded machine. `planResolveSnapshots_admitted_eq` reuses P3's
existing read-side admission and its original fallback; no additional cache
provenance is trusted.

Mapped CLI raw/log replies use `Foot/CliRead.lean`: `source_eq`, `raw_eq`,
`logText_eq` and `reply_eq` preserve the existing loaded endpoint bytes,
including binary files, missing/conflicted files and folded log limits. They
use the per-key reads underlying `showRd_eq` and `showLogRd_eq`; the remote
wire format is different from those local action renderers.
`logTextStreaming_eq` preserves the complete renderer while retaining only
merge IDs and the requested rows, including duplicate IDs and unusual order.
`Foot/ConflictsRead.lean` supplies the existing optimized item renderer from
mapped reads and kept flag rows. `items_eq`, `acts_eq` and `plan_eq` preserve
the complete reference list and refresh-before-resolve hint; `plan_batch`
and `plan_server` establish no store batch or server actions. Premises are
the existing read agreement, loaded-state invariant and `Agent.TabOK` for
the rows. `rowsFor_eq` preserves the site's existing prefix/hash/count/nodup
cache validation; it does not derive `TabOK` from untrusted text. Cache
provenance remains the existing shell boundary. Missing or stale tables use
the original fallback. `conflictsFrom_eq` tests live membership before
flattening and preserves the original numeric order for arbitrary sources;
`inodeBound_eq` computes the same bound without a list of every edit ID.
`preparedReader_eq` and `preparedReaderFused_eq` let local conflicts use the
daemon's compact reader under the existing load, invariant and mapped-table
certificate. Large local stores select it using the existing size policy;
the explicit loaded selector remains available. There is no new trusted
function or axiom. The mapped
HTTP read deadline now uses the existing asynchronous timer, retaining the
same deadline and capped worker lifetime without sleeping a shared worker.

Local land's `Foot/LocalLandPrepared.lean` reuses the daemon's prepared compact
reader and P5's `ReplyTabPlan.nativePlan`. `prepared_tree_plan_eq` preserves the
complete previous local plan at the same provenance, using the existing load,
invariant, mapped-table, text-index and flat-prefix certificates. The fused
metadata, shared tree snapshots and streamed per-file lifetimes have proved
equalities; no new trusted reader or cache stamp is added. The missing numeric
text index is written by the IO shell and reopened through `FootRead.textIndex`'s
existing exact-byte verifier. `LocalLandPolicy.gated_eq` explicitly retains
C27-G's collision and `Twin` premises. The saved canonical Mochi/Cove origin
is an operational provenance assertion, not a proof of `Twin`; unknown origins
keep history, with explicit `MOCHI_HOT=0/1` overrides. The policy question and
default are recorded in C27-R-local-land-provenance (1548).

Local refresh and resolve consume that same reader and numeric text-index
producer without changing either producer or the daemon. The flat prefix built
by the old local route is unused by these commands (`refresh_table_irrelevant`,
`resolve_table_irrelevant`). `LocalRefreshResolve.prepare_eq` and
`preparedPlan_eq` preserve the existing reader and complete plan at the same
provenance and flags. `preparedPlan_reference_eq` additionally relates the
prepared entry to the old cold client plan; its cold producer discharges the
flags premise in the final equality. The tree-operation cache also preserves
the reader. The existing C27-G collision
and `Twin` premises remain explicit. Cold flags use `ConflictsCold.cold`'s exact checker;
`coldRows_sound` derives `Agent.TabOK` under the existing load, invariant,
reader-agreement and key-cache certificates. No absent table is asserted empty.
The local consumer now keeps this preparation through its inner attempt
(`LocalRefreshResolveStream.coldPreparedPlan_reference_eq`), with the same
read admission, fallback and resolve policies. `RefreshByteViews.readResult_eq`
keeps whole-view content comparisons on byte arrays; `LocalResolveKeys.tryResolve_eq`
reuses the existing indexed/thin reply, with `callback_thin` and the unchanged
append/retry certificates. These add no IO or trust entry. TreeRefreshMap and TreeReadMapResolve
preserve queries under Keeps/Valid. Local refresh and resolve reuse P2's
LocalLandQueries preparation: its exact source reader remains separate from
the compact query reader, which is never claimed to satisfy Rd.Agrees.
TreeQueryCold.cold_eq checks every historical prefix with compact tree pasts;
its trace retains the existing exact placement cache. A fresh workspace's
single-head refresh uses the existing workspace-open projection, rather than
asserting global TabOK for an absent flags table. TreeQueryResolve and
LocalQueryRefresh preserve candidate construction, reports and fallbacks;
TreeQueryAdmission still checks exactly the original candidate and preserves
the original admission result. TreeQueryRefresh also preserves recovery-side
and read-seen guards. LocalQueryRR.plan_eq composes the complete local plan
back to the old cold clientPlanTab under the existing load, invariant,
Written/TextIndexWritten, collision and Twin premises. The separate
withFlagReads_eq proof covers compact command preprocessing. All safety and
key-bound certificates are derived from those existing contracts. No trusted
primitive, statement, policy acceptance or assumption is added.
Request-local tree/base/file caches have unconditional reader equalities
(`LocalQueryCache.reader_eq`, `LocalQueryRR.reuse_eq`). Small-file FRC caches
retain the workspace base and head; refresh retains base and target flat line-ID
tables without an additional target FRC cache. `LocalResolveFlat`
derives the base table's `TabIFor` from the existing contracts and preserves
the complete actions/candidate option. `LocalFlatRead.build_exact` derives a
flat-table observation property directly from the queried reader, without
assuming `Rd.Agrees`. `LocalRefreshViews.singleClean_eq`, `singlePlan_eq` and
`readPlan_clean` reuse those tables and already checked clean results while
preserving the old snapshot, side-file and continuation behavior.
P2's `LocalRRQueries.prepare` shares historical roots and unconditionally
equals the old preparation. The compact query reader gains no agreement premise.
`TreeQueryRecent.reader_eq` bounds retained historical roots to a recent window;
older queries run the original table fold. `LocalLand.fusedDataKeys_eq` reuses
the fused scan's key metadata for dependencies. `ColdRowsShared.rows_eq` keeps
only IDs, dependencies and read paths between the edge and flag scans, with
the original object fallback outside the cache. These are unconditional
equalities; no cache-validity or reader-agreement assumption is added.
The known-origin assertion and `MOCHI_HOT` override have the existing local-land
meaning; an origin string is not a proof of provenance. Unknown origins keep
the compatibility planner. `MOCHI_LOCAL_RR=0` selects the original route for
controlled diagnostics. The text-index IO still reopens through the existing
exact-byte verifier, and there is no new trusted primitive, stamp or axiom.

Workspace diff uses `Remote/WorkspaceDiff.lean`: `entriesA_eq` preserves the
existing status path classification and byte-list lookups for arbitrary arrays,
including duplicate paths. Only changed file bodies become byte lists.
`text_hunks` uses the original conflict hunk renderer; `segments_before` and
`segments_after` retain its exact old/new lines. Binary changes and empty
additions/removals have explicit display records. `basisPlan_readonly` proves
the one-shot basis plan has no batch or server writes; `basisPlan_contents`
identifies its payload with the existing checkout-side baseline under the
existing loaded-state invariant. All six proofs use standard axioms only.
Loaded and mapped readers reuse `RefreshRd.viewFilesAnyB_eq` and its existing
read-agreement/invariant premises. Conflicted bases select the same checkout
side as workspace status. No existing spec definition or theorem changes.


The loaded landing declaration reader uses a request-local lazy path table and
line-id maps (`Hot/DeclLinesCached.lean`). Its `lookup_eq`, `lineMap_eq`,
`stmt_eq`, and `reads_eq` prove equality to the existing first-success file
lookup, first-wins line lookup, and complete ordered declaration reads for
arbitrary inputs. `declReadsIndexed_eq_cached` installs that equality before
the current reader is compiled. The byte scanner and all gates are unchanged;
this adds no trusted function, primitive, or state-validity assumption.

Declaration spans use `Hot/SpanRanks.lean`: first-occurrence anchor ranks
replace repeated serial-list searches, and the current span reader explicitly
calls the existing linear position scan with first-wins hash deduplication.
`fwd_eq`, `prep_eq`, `inside_eq`, `use_eq`, and `withTable_eq` prove equality
for arbitrary serial lists, histories, delayed tables, and duplicate or missing
entries. Both compiler substitutions precede the current reply callers. The
serial replay and conservative fallback are unchanged. No trusted entry or
additional state invariant is introduced.

`Hot/DeclMarks.lean` retains compact first-occurrence `:=` marker sets while
streaming the existing declaration parser. Used theorem statements reuse those
sets, avoiding a second file-order reconstruction and retaining no file text.
`marks_contains`, `lookup_eq`, `stmt_path_eq`, `decls_eq`, and `reads_eq` preserve
the existing scanner, first-success path lookup, first line-ID occurrence, and
complete ordered declaration reads for arbitrary inputs. `reads_eq_marks` is
installed before the current caller is compiled. There is no additional trusted
entry, invariant, cache lifetime, or admission change.

P4 preparation uses `Hot/P4Array.lean` to compare file line IDs and byte arrays
without converting both file bodies into byte lists. `sameLines_eq`, `same_eq`,
`compareLines_eq`, `step_eq`, `rebase_eq` and `run_eq` preserve the complete
existing results for arbitrary inputs. The delayed original renderings for
differing files reuse cached array lines, so each graph is flattened once.
Two compiler equalities activate both the
prepared-tree and ordinary landing callers before they compile. These proofs
use only the standard axioms; there is no new trusted entry or state premise.

Resolve admission is now transactional (Remote/ResolveAtomic.lean): a newly
planned resolve with a nonzero exit is refused before the existing WAL receives
a batch. failed_no_effects, accepted, make_success and reference_success prove
the refusal has no store, event or workspace effects, and retain the original
complete successful plans and the reference callback's closed-item test. This
deliberately strengthens admission; the existing reference resolve planner and
its theorem statements are unchanged.

Remote/ResolveRefusalGuard.lean adds the outer refusal policy at the IO
boundary, including recognized retries with no batch. guard_refusal_no_effect
proves every refusing resolve has no batch, server effects or reply effects;
guard_success and guard_effect_free preserve those complete old plans exactly.
The inner guard and reference planners are unchanged. ResolveRefusalPacked
checks packed action tags without expanding workspace bytes; packed_eq and
packedB_eq prove equality with the loaded policy. No trusted entry is added.

Remote/ResolveReplyEffect.lean annotates successful JSON resolve replies with
Kiran's approved per-attempt claims and a separate replayed_change. claim_eq,
readOut_outJ and resolve_reply_agrees relate the serialized fields to the
actual Plan's effects. annotate_effectOnly preserves the complete store,
workspace and event action trace and bytes; annotate_non_success,
annotate_human and annotate_other retain all other complete plans exactly.
retained_report preserves every other JSON field in order. The packed form
uses a tag/path-only shadow (shadow_claim, packed_eq), expanding only stdout
JSON. It never expands file/event/store arrays. No trusted entry is added.

Remote/ResolveSeen.lean requires the workspace base to include every landed
writer of the named or edited file keys. covered_iff, targets_written,
guard_eq_old and accepted prove this admission condition; reads_eq_loaded
preserves it across loaded and mapped reads. The edited keys are decoded only
from the new candidate batch, so omitting an F ID cannot bypass the check.

Remote/ResolveSides.lean saves the exact request bytes as PATH.workspace-N
before any original workspace write runs, alongside the existing numbered
sides. Every flagged land reply, including a recognized retry, says to refresh
before resolving and gives the side-file location. These are recovery files only:
ownB_eq, ownB_contains, extras_notAppend, add_batch and add_server preserve the
original store batch, server events, and the original reply order.
ResolveSidesRd.extras_eq and add_eq give the identical policy from mapped
per-key reads under the existing read-agreement and state-invariant contracts. The local list-byte form is proved equal by extrasL_eq and addL_eq.
Only the standard axioms are used; no trusted entry is added.
ResolveAtomic.makeA_eq and ResolveSides.makeA_eq retain the local byte-array
store reader with exactly the same policy as the list-byte fallback.

Loaded snapshot comparison uses `SnapshotMemo.lineOpsTA` to compare cached
line arrays directly. `lineOpsTA_eq` and `lineOpsT_eq_array` preserve the entire
original build/memo pair for arbitrary caches and states, including all original
changed-file and missing-cache fallbacks. Both proofs use only the standard
axioms; there is no new trusted entry or cache-health premise.

## The files

Every file below is trusted: unverified code that ships, the crash model's
assumptions, and the scripts that publish builds. This block is the one list:
the forge's Proofs tab reads it from `main` (`Forge.Site.tcbFiles`; an entry
ending in `/` is every file under that directory) and shows each file with its
line count, and `tools/tcb_files_check.py` fails if an entry names no file or
a file this document names is missing from it. The sections below say what
each file does. Test drivers (end of this document) do not ship and are not
listed.

```tcb-files
spec/Main.lean
spec/Mochid.lean
spec/Mogi.lean
spec/LeanFacts.lean
spec/MochiWasm.lean
spec/Mochi/Shell/
spec/Mochi/Crash/FS.lean
spec/Mochi/Disk/IxWrite.lean
spec/Mochi/Disk/KeyWrite.lean
spec/Mochi/Disk/MirrorCli.lean
spec/Mochi/Disk/RTabBuild.lean
spec/Mochi/Disk/RTab2.lean
spec/Mochi/Disk/RTab2Run.lean
spec/c/mochi_dispatch.c
tools/mread/mread.c
spec/c/
tools/linux/mochi-reads.c
tools/wasm/uv_stubs.c
tools/lake_imports.py
tools/checked_merge.py
tools/checked_refresh.py
tools/site/mochid/head-view.py
tools/site/mochid/auto_checked_merge.py
tools/site/mochid/mochi-auto-merge
tools/site/mochid/install-auto-merge.sh
tools/site/mochid/mochi-auto-merge.service
tools/site/mochid/mochi-auto-merge.timer
tools/site/mochid/deploy-from-mochi.sh
tools/site/mochid/publish-clients.sh
tools/site/mochid/install-client.sh
tools/site/mochid/deploy.sh
tools/site/mochid/install.sh
tools/site/mochid/memory-max.sh
machine/kraken/MochiMmap/Decode.lean
machine/kraken/MochiMmap/DecodeC.lean
machine/kraken/MochiMmap/DecodeD.lean
machine/kraken/MochiMmap/DecodeE.lean
machine/kraken/MochiMmap/DecodeF.lean
machine/kraken/MochiMmap/Vector.lean
machine/kraken/MochiMmap/VectorDecode.lean
machine/kraken/MochiMmap/VectorFetch.lean
machine/kraken/MochiMmap/LegacyVector.lean
machine/kraken/MochiMmap/LegacyVectorFetch.lean
machine/kraken/MochiMmap/Stack.lean
machine/kraken/MochiMmap/SliceSave.lean
machine/kraken/MochiMmap/SliceReturn.lean
machine/kraken/MochiMmap/Machine.lean
machine/kraken/MochiMmap/Execute.lean
machine/kraken/MochiMmap/Executor.lean
machine/kraken/MochiMmap/U64Executor.lean
machine/kraken/MochiMmap/NatRuntime.lean
machine/kraken/MochiMmap/ByteArrayABI.lean
machine/kraken/MochiMmap/ByteReturn.lean
machine/kraken/MochiMmap/ArrayReturn.lean
machine/kraken/MochiMmap/EqExecutor.lean
machine/kraken/MochiMmap/EqCall.lean
machine/kraken/MochiMmap/NearCall.lean
machine/kraken/MochiMmap/MemcmpRuntime.lean
machine/kraken/MochiMmap/AllocRuntime.lean
machine/kraken/MochiMmap/AllocAbiRuntime.lean
machine/kraken/MochiMmap/MemcpyRuntime.lean
machine/kraken/MochiMmap/ReleaseRuntime.lean
machine/kraken/MochiMmap/ClassRuntime.lean
machine/kraken/MochiMmap/Canary.lean
machine/kraken/MochiMmap/World.lean
machine/kraken/MochiMmap/LinuxOpen.lean
machine/kraken/MochiMmap/LinuxOpenAbi.lean
machine/kraken/MochiMmap/ErrnoLocation.lean
machine/kraken/MochiMmap/StatRuntime.lean
machine/kraken/MochiMmap/MallocRuntime.lean
machine/kraken/MochiMmap/MmapRuntime.lean
machine/kraken/MochiMmap/RuntimeEngine.lean
machine/kraken/MochiMmap/EqCallMemory.lean
machine/kraken/MochiMmap/Rules.lean
machine/kraken/MochiMmap/U8Spec.lean
machine/kraken/MochiMmap/U64Loop.lean
machine/kraken/MochiMmap/Rel32.lean
machine/kraken/MochiMread/FillVector.lean
machine/kraken/MochiMread/FillDecode.lean
machine/kraken/MochiMread/FillScalar.lean
machine/kraken/MochiMread/ReaderDivide.lean
machine/kraken/MochiMread/ReaderEngine.lean
machine/kraken/MochiMread/ParseCode.lean
machine/kraken/MochiMread/SyscallArchitecture.lean
machine/kraken/MochiMread/SyscallReturn.lean
machine/kraken/MochiMread/SyscallMachine.lean
machine/kraken/MochiMread/ScalarFallback.lean
machine/kraken/MochiMread/StringCode.lean
machine/kraken/MochiMread/StringMachine.lean
machine/kraken/MochiMread/NumberDecoder.lean
machine/kraken/MochiMread/NumberMachine.lean
machine/kraken/MochiMread/SpanBitReset.lean
machine/kraken/MochiMread/SpanCpu.lean
machine/kraken/MochiMread/ErrorDecoder.lean
machine/kraken/MochiMread/ErrorWorld.lean
machine/kraken/MochiMread/SpanErrorCpu.lean
vendor/kraken/Kraken/X64/Syntax.lean
vendor/kraken/Kraken/X64/Semantics.lean
vendor/kraken/Kraken/X64/OmniSemantics.lean
vendor/kraken/Kraken/Mem.lean
vendor/kraken/Kraken/ToBytes.lean
vendor/lean-zip/c/
vendor/lean-zip-common/c/
```
## `mochi` (`spec/Main.lean`, with the store shell in `spec/Mochi/Shell/Store.lean`)

`localLog` selects the existing mapped or checkpoint-loaded reader and prints
`Foot.LogAll.bodyRd` or `body`, with no batch or checkpoint. `bodyRd_eq`
preserves the bytes under the existing `Rd.Agrees` contract; `body_reference`
identifies them with the existing unfiltered `ChangeInfo.of` metadata and CLI
renderer. `row_mem` includes every stored object, including internal merges,
with its original dependencies. Text defaults to 20 landed rows, newest first;
JSON retains all submitted rows. The loaded/mapped HTTP handlers use the same
proved bodies for `/api/cli/log-all/N`, `/api/cli/log-json` and legacy log text
routes; `replyRd_eq` preserves their complete response bytes. New clients report
a failed complete-log request instead of falling back to filtered forge rows.
The older filtered LocalLog helpers, forge browser and reference diagnostic
`showLog` keep their definitions and existing theorem statements.

Loaded everyday reads (C27-R-loaded-reads) add no trusted files, axioms or FFI.
`Main.statusInputB` walks the same files and reads the same base as `agentInputB`,
without reading metadata unused by status (`Remote.StatusInput.status_eq`).
`httpPost` suppresses curl's `Expect: 100-continue` wait; `forgeGet` and
`forgeGetB` negotiate content decoding with curl, and the latter reads stdout as
bytes, including invalid UTF-8. `remoteRead` tries the additive `/api/cli/*`
endpoints for text output and falls back to the existing JSON route on failure;
`--json` retains that route. These transport and fallback choices remain shell
logic. `Remote.CliRead.body_eq` proves success bytes equal the old CLI renderer.

`Mochid.serveCliRead` pins `d.pub` and uses the existing read admission, soft
deadline and hard watchdog. Its loaded-loop-private path cache starts empty;
each entry is computed from the pinned snapshot and reused only for that exact
monotonic published generation (`CliRead.replyPaths_eq`'s agreement premise).
Snapshot pinning, generation identity and cache maintenance remain trusted I/O
shell responsibilities. Log does not need this cache. Only the loaded planner
uses `LoadedStatus.cached`; `cached_eq` preserves the entire old plan and both
replan cache components for every input, without a new cache-soundness premise.
The two loaded read handlers use `Std.Async.sleep` deadlines rather than
blocking `IO.sleep` tasks; the millisecond budget retains the old UInt32
conversion. Native async timers leave shared workers available after a read
wins. Scheduling and timeouts remain shell responsibilities. Mapped-mode
planners, timers and admission are unchanged by this work.

Loaded compact status (C27-R-status-clone) uses the same trusted shell files.
`Mochid.statusBasisFor` computes canonical `viewFilesBA` values from its pinned
published snapshot; its daemon-private cache holds at most four entries
and 128 MiB of estimated content and path storage. It retains numbered
dictionaries across publications using immutable-history agreement, checking
membership in the pinned snapshot before every hit; unrelated landings do not
make all workspaces cold. `serveStatusRefs` uses the
existing read slots, soft timer, hard watchdog and memory accounting. Its POST
retains `/api/v1`'s token and body-cap checks before taking a read slot. Mapped
handlers and old endpoints are unchanged. `StatusBasis.full_plan_eq` identifies
the resulting plan with the old planner under explicit snapshot, numbered-base,
main-membership and canonical-workspace premises.

The client stores an optional canonical dictionary at `.mochi/status-basis`,
keyed by the exact remote URL and immutable numbered change, through an atomic
rename. Cache persistence and agreement with bytes previously received from
that remote are shell invariants, as snapshot identity is for the daemon's
caches; this is not a Lean axiom or an assumption that equal hashes imply equal
files. Never populate the dictionary from a working tree. New workspaces prime
it with the additive canonical-basis GET; existing workspaces bootstrap on their
first status. Missing, malformed, oversized or wrong-URL helpers are discarded.
On a base change the old dictionary can still encode exact file references;
the reply supplies the new canonical dictionary relative to the exact request
files. `StatusRefs.unpack_pack`, `hint_roundtrip`, `basis_roundtrip` and
`envelope_roundtrip` prove exact reconstruction and preservation of the old
response body, without ordering, uniqueness, clean-workspace or hash premises.
Every reference requires full byte-array equality. A transport/base failure
falls back to the old status path; unsupported servers are probed with a GET
before sending file bytes. Arbitrarily edited valid helper metadata is outside
the cache-agreement invariant, just as editing the store's private indexes is.
The full dictionary stays immutable between bootstrap reads. Changes to its
canonical baseline are stored in the at-most-1-MiB `.mochi/status-tip` overlay,
relative to the full dictionary, and bound to its URL and origin number.
`tip_roundtrip` proves exact reconstruction. A malformed, oversized or
mismatched overlay leaves the valid original dictionary usable; interrupted
root/overlay updates cannot apply an overlay to a different origin. This
avoids a full helper rewrite on the first status after land or refresh.

Full-history clone/pull validation uses `PullHash.checkLoad_eq_hash` to compile
the old client check through `Foot.bootScanHash`, and `apply_eq_hash` recompiles
its caller so the new check is used in native code. `bootScanHash_eq` is an
unconditional equality for arbitrary object/log bytes, preserving all failures.
It reuses the existing proved object builder and hash lookup cache; duplicate
hashes still require exact byte equality. No default clone behavior, wire
format, loaded-state retention, WAL operation, trusted file or FFI is added.
`Impl.Fast.Sha256R` carries the eight SHA-256 working words in scalar loop
arguments, constructing a vector only after the rounds. `rounds_eq`,
`compressR_eq` and `sha256_eq` identify it with the original vector-based hash
for every input. The full-history client's builder and bounded pull request
use it (`build_eq`, `PullHash.request_eq_hash`); no hash-security assumption is
added and the original hash API and specification definitions are unchanged.

`readArr`, `walk`, `perform`, `fsyncPath`/`truncatePath`, `sys`, `ckLoop`/`ckWrite`, `performAll`, `codeOf`, `runProc`, `readOrEmpty` and `lockStore` live in `spec/Mochi/Shell/Store.lean` (moved unchanged, C18), so `mochid` shares them.

| Function | What it does |
| --- | --- |
| `walk` | Lists every regular file under a directory, recursively, as (path components, bytes). It does not enter a directory whose name `Cli.skipDir` (core) rejects. Order is irrelevant: the core sorts. A SYMLINK is recorded as its own target and never read through (C27-R-modes-land): `System.FilePath.symlinkMetadata` is the lstat, so a link is seen as a link before anything opens it, and `readLinkTarget` reads the target. That is what keeps a link to a directory from being entered -- which landed everything under it twice, once under each path, and lost the link -- and a dangling link from aborting the command (`uncaught exception: no such file or directory`, nothing landed); and it is the same thing `mogi import` stores for git's 120000 blob and the checkout's `applyModes` passes to `ln -s`, so a link round-trips. A link whose name `skipDir` rejects is skipped like the directory it stands for. Bounded: it reads, never writes, and a `readlink` that cannot answer leaves the path out rather than guessing. Checked by `tools/fuzz/regress/walk_dangling_symlink_aborts.sh` and `walk_symlink_dir_lands_twice.sh` (both REPRODUCED on the deployed client, both ok here). |
| `readLinkTarget` | The target of a symlink, as `readlink -- PATH` prints it (first line, no trailing newline, because the checkout passes the content to `ln -s` as it is). `none` on a non-zero exit, which the walk reads as "not a link it can record". Trusted because reading a mode or a link is no more in the `Action` vocabulary than setting one; see `applyModes` and `walkModes`. |
| `Shell.Upload.pack`, `unpack` | `spec/c/mochi_upload.c` calls zlib's buffer API. The client checks the frame round trip byte for byte. The receiving shell checks authorization and wire length before reading, bounds the allocation by the landing body cap and requires one complete stream with exact input consumption and output length. The ordinary versioned request decoder and admission checks receive those bytes. |
| `fsyncPath`, `truncatePath` | The C shim `spec/c/mochi_fs.c`: `fsync` (`fcntl(F_FULLFSYNC)` on macOS) of a file or directory by path, and `truncate`. Lean's runtime has neither. Each call is made again on `EINTR`. |
| `writePath`, `writeFileR` | `c/mochi_fs.c`: writes bytes to a file (at offset 0, appended, as a new file, or appended creating it) with `open`/`write`/`close`, no stdio buffer. `open` and `write` are made again on `EINTR`, and a partial `write` continues after the bytes it wrote, so no byte is written twice (an `EINTR` after `close` is not an error: the descriptor is released). Returns 0 or the errno. |
| `retryIntr`, `pathExistsR`, `isDirR` (`Mochi/Shell/Retry.lean`) | Runs an action again while it fails with `IO.Error.interrupted` (`EINTR`). Used only for actions that did nothing when interrupted: reads, rename, unlink, mkdir, directory listings. `pathExistsR`/`isDirR` are `pathExists`/`isDir`, which report an interrupted `stat` as "absent", retried. Every `.mochi` call of the shell (`sys`, `readArr`, `readOrEmpty`, `perform`'s store writes, `agentInput`, `savedRemote`, `clone`) goes through these or `writePath`; `tools/remote/eintr_test.sh` checks it under injected `EINTR`s and real signals. |
| `lockFile`, `StoreLock` (`c/mochi_fs.c`: `mochi_lock_path`, `mochi_unlock_fd`) | `open(O_CREAT\|O_CLOEXEC)` and `flock(LOCK_EX)` (with `LOCK_NB` when not waiting), each made again on `EINTR`; the descriptor, "held by another process" (`EWOULDBLOCK`), or an error. Replaces Lean's `Handle.lock`/`tryLock`, which crash (null file name) when `flock` fails with `EINTR`. |
| `sys` | Performs one system call of the crash model (`Mochi.Crash.Call`) on `.mochi/<name>` and returns its `Ret`: read, create (`eexist` if present), rename, write at offset 0, append, truncate, `fsync`, unlink, `fsync` of `.mochi`, `mkdir .mochi`, `fsync` of `.`. Any exception is `err`; an interrupted call is made again (`retryIntr`, `writePath`), never `err`. Trusted to behave as the model's `Step` (`spec/Mochi/Crash/FS.lean`), including that the real file system meets the model's assumptions. |
| `performAll` | Performs a command's messages (`perform`). |
| `runProc` | One `mochi` process: follows `Mochi.Crash.walNext` from `.bootO`, performing each call with `sys`; when the boot reports, asks the core (`make`, see `main`) for the command's batch, messages and checkpoints; supplies the batch once when `wal` asks; prints the messages and then writes the checkpoints (`ckWrite`) only after the acknowledgement (or at once if there is no batch); exits when `wal` asks for another batch or stops. Its calls follow `walNext` exactly (`Mochi.Crash.Run`/`CliTrace` are this as relations: `cli_exec`, `cli_t10`, `cli_t10_stable`), but it does decide, unproved: it supplies the batch only once, prints the messages only after `.ack` (so output means durable: shell logic, not a theorem), exits on the next `recv` or `.stop`, and reports an error if a begun batch was not acknowledged. |
| `readArr` | Reads `.mochi/head` as a `ByteArray` (`IO.FS.readBinFile`, no conversion); an absent file reads as empty. |
| `perform` | Performs one `Cli.Action`: write bytes to stdout, a message to stderr, create a directory, append bytes to a file (open in append mode, write, flush), or overwrite a file (a file outside `.mochi` through `Cas.materialize`, below). Also (C13): `appendAfter` appends to a file outside the store (the event log), `rmtree` removes a directory tree or a file if it exists (a file: `mochi refresh` removing a file `main` removed), `exit` does nothing (it is read by `codeOf`). A `.write` at a path that is a SYMLINK removes the link first (`symlinkKind`, an lstat; C27-R-refresh-cannot-drop-modes): writing by path would otherwise follow the link and put the bytes in the file it points AT -- measured on head 1705, where repointing a landed symlink on main and refreshing wrote the new target text into the file the stale link pointed at, destroying a file the refresh never meant to touch while the link itself came out looking right. Checked by `tools/fuzz/regress/refresh_writes_through_symlink.sh`. |
| `ckLoop`, `ckWrite` | Write each checkpoint to `.mochi/head` by stepping `Mochi.Crash.ckNext` from `.begin b` (of its `toList`: the crash model's writer takes a byte list), performing each system call with `sys`, until it reports or stops (`ckpt_atomic` is about this program). A failed write is not an error: the next load replays. |
| `forge` | `mochi forge QUERY`: parses the query with `Forge.Api.parseQuery`, refuses a missing `.mochi`, reads `.mochi/head` with `readArr`, and runs `runProc` with a `make` that runs `Forge.Fast.serveC` as `shellServe` does: through the checkpoint, without the objects first, with them if asked. It keeps the plain actions and passes them through `Mochi.Crash.batchOf`, with no checkpoint written. `Forge.Fast.serveC_eq`: on files `mochi` produced, this prints exactly `Forge.Api.serve`, whose batch is always empty (`Forge.Api.forge_readonly`). So the process only boots and prints one JSON answer (`Forge.Api.serve_decode`). |
| `readOrEmpty` | Reads a file as bytes; an absent file reads as `[]`. Used for `DIR/.mochi/base`. |
| `agent` | `mochi workspace`, `land`, `conflicts`, `resolve` (C13): walks the command's directory (`ACmd.dir?`) if it exists, reads its `.mochi/base` and `.mochi/reads`, C17's gate inputs `.mochi/pinned`, `.mochi/facts` and `WS/.mochi/facts` (all empty if absent, and then the gate reports that it did not run) and the clock (`Std.Time.Timestamp.now`, milliseconds since the epoch, used only for event timestamps), then runs `runStoreA` with `makeA` = `Mochi.Crash.batchOf` of `Agent.runARWUA` (the store's two files as byte arrays; `runARWUA_eq`: the actions of `runARWU` on their bytes) and no checkpoint. The core decides everything else, including the exit code and the event lines. |
| `workspaceDiff` | Reads the workspace files and numbered base, obtains that base from the remote's `diff-basis` (or legacy clean `basis`) endpoint or a local array-loaded store, then prints `WorkspaceDiff.entriesA` with the existing hunk renderer. It accepts a remote baseline only when its decoded number matches the requested base. It neither writes files nor treats the working tree or a client cache as the baseline. |
| `codeOf` | The process's exit code from performed messages: the core's last `exit` if there is one, else 0 unless a message was an error. `runProc` uses it for the messages it performs (after the acknowledgement, or at once without a batch). |
| `lockStore` | If `.mochi` exists, takes an exclusive `flock` on `.mochi/lock` (`lockFile`, waiting). Unproved decision: `mochi` processes run one at a time, which is the store protocol's model (one process); parallel agents would otherwise load the same state and both write change `n + 1`. |
| `run` | Before human `workspace new --base head` and `refresh`, explains on stderr that multiple heads cause an automatic merge landing; JSON and explicit-base checkout are quiet. Valid remote-only read forms without `--remote URL` print a concise option hint and exit 2 before local parsing. For `checkout`/`land`/`conflicts` (`Agent.parseA`), refuses (unproved) if there is no `.mochi`, then calls `agent` (no checkpoint is written; the next command replays the records since the last one). Otherwise: For `search ARGS`, refuses (unproved) if there is no `.mochi`, then runs `runProc` with a `make` that has no batch and no checkpoint and whose messages are `Search.run ARGS` (proved core, `spec/Mochi/Search/`) on the bytes the boot reported: a read-only command. Sends `forge ...` to `forge`. Otherwise calls `Cli.parse`; reads `.mochi/head` with `readArr`; decides (unproved) to refuse commands other than `init`/`recover` when there is no `.mochi`, and gives `init`/`recover` a `make` with no batch; for `snapshot DIR`, runs `walk DIR`; runs `runStoreA` with the command's `makeA`, which runs `Fast.runCA` on the head and the log as a byte array without the objects, and again with the objects as a byte array only if asked (as `CkptRefine.shellRun`; `runCA_eq`: the actions of `runCB` on their bytes), and splits its actions into `Mochi.Crash.batchOf` of the plain actions and the checkpoints; exit code 0 unless a message was an error or the protocol stopped. |
| `main` | Takes the lock without waiting (`tryLockStore`); if another process holds it (the `mochid` daemon holds it for its whole life), records that in `storeBusy`. Calls `run`, and releases the lock after it returns (using the handle there keeps it open until then). |
| `tryLockStore` | If `.mochi` exists, tries an exclusive `flock` on `.mochi/lock` without waiting (`lockFile`): the lock, or that another process holds it. |
| `lockMark`, `writeLockMark`, `lockMarkIs` | The process that takes the store lock writes a mark (its lock fd and the monotonic clock) into the file it locked, and can ask later whether `.mochi/lock` still holds that mark. Unproved decision, and a detector rather than a lock: `flock` is held on the open file, so a `.mochi/lock` that someone removes -- a leftover file looks stale and deleting it is the obvious thing to try -- stops excluding anyone, and the next `mochi` creates and locks a new file at the same name. Two `mochi pull`s then appended the same records to one clone and left it unloadable ("duplicate change 1175"); `mochi pull` now checks the mark immediately before its append and refuses with a message naming the cause (C27-R-pull-race, `tools/remote/pull_race_test.sh`). A write failure is ignored: without the mark the check only loses its detector. |
| `runStore` | One store command for `run`, `forge`, `agent` and `search` (`run` and `agent` take `runStoreA` instead; see its row). Without `storeBusy`, exactly `runProc`. With it (another process holds the lock): reads the store lock-free (`readLockFree`) and runs the command's `make` on what it read. Unproved decisions: if `make` has no batch and its messages only print (`printsOnly`: `out`, `err`, `exit`), it performs them and writes no checkpoint; otherwise it waits for the lock (`waitLock`) and then runs `runProc` as usual, or prints `busyWrite` and exits 1. `Crash.lockFree_clean`: what it read is a clean store, the files the locked boot's fast path would report unchanged, so `make` is run exactly as `runProc` would run it on files holding those bytes. That the read is a state the store was really in is argued in `Crash/LockFree.lean` and checked by `tools/lockfree_check.py` (every interleaving with the writer, with failures, repairs and recoveries) and `tools/remote/lockfree_test.sh` (against the daemon). |
| `readLockFree` | Reads `.mochi/log`, `.mochi/objects`, `.mochi/dirty` and `.mochi/log` again with `sys`, in that order, and asks `Crash.lockFree` (proved core) whether to use them; reads again every 50 ms while it refuses, up to 200 times, then gives up with a message. |
| `readStoreArr` | `sys (.read f)`'s bytes as a `ByteArray`: `some` exactly where `sys` answers `.data`, `none` where it answers `.enoent` or `.err`. The same retry contract as `readArr` (`retryIntr`). Trusted as `sys` is. |
| `readLockFreeA` | `readLockFree` with the files as byte arrays (C27-R-client-ux item 1): the same four reads in the same order -- log, objects, marker, log, with `readStoreArr` for the three file reads and `sys` for the marker -- and `Fast.lockFreeA` in place of `Crash.lockFree`. `lockFreeA_eq`: it accepts exactly what `Crash.lockFree` accepts and holds its bytes, so `lockFree_clean` applies to it unchanged; the 133 MB objects file is never turned into a `List UInt8`. Same retry (every 50 ms, 200 times). |
| `cleanArrays` | The store's two files as byte arrays when the protocol's boot would take its fast path: the same three reads `walNext` makes from `.bootO` -- objects, log, marker -- in that order, with `Fast.validB` for `Crash.fastOK`'s torn-tail test (`validB_iff`: `Crash.valid c = c`). `none` when a file is absent or the marker is present, i.e. exactly when recovery has to run, and the caller then takes the unchanged list protocol. Unproved decision: that these three reads stand for the boot's, which is the same assumption the daemon's `bootArraysFromFiles` makes (`fastBootArrays_follows`). |
| `runProcA` | One `mochi` process on a clean store, from its two files as byte arrays. On a clean store `walNext` from `.bootO` reaches `.fastRec co cl`, whose report is the bytes `runProc` hands `make` and whose continuation is `.serve co.length cl.length`; so `makeA ob lb` stands for `make ob.toList lb.toList` and the rest of the protocol is `runProc`'s, entered at `.serve` with the command's batch already in hand. `walNext` asks for a batch only at `.serve` and this process answers once, so the batch is supplied as a constant and `make` is never consulted again. The same unproved decisions as `runProc`, and one more: that `cleanArrays` stands for the boot. |
| `runStoreA` | `runStore` with the store's bytes as byte arrays (C27-R-client-ux item 1): the same `storeBusy`, `printsOnly` and `waitLock` decisions, with `readLockFreeA` for the lock-free read and `runProcA`/`runProc` for the locked one. `makeA` stands for `make` on the files' bytes -- `Agent.runARWUA_eq` for the agent commands, `Fast.runCA_eq` for the rest -- so it decides nothing `runStore` did not. Why: the local CLI passed the whole store as `Bytes` (`List UInt8`), about 133 million cons cells on a 133 MB clone, and `land`, `workspace status`, `show` and `log` were killed under a 4 GB limit; this is the same load the daemon does (`FState.loadB`). |
| `FootRead.tabHash`, `openTables`, `reuse`, `build`, `buildMeta`, `tables`, `tablesTasks`, `snapshot` (`Mochi/Shell/FootRead.lean`) | The mapped reader for a one-shot client (C27-R-client-ux item 1), the daemon's `footprintTables` as a process that answers one command and exits: the index and the writers' four tables in `.mochi/footprint`, written by the same proved builders (`Disk.bootScanLocated`, `Disk.locatedIndex`, `Foot.writersTabsShared`, `Disk.ownRowsScan`, `Disk.monoState`) and stamped with the same `Disk.FootStamp`, so a client and a daemon on one store share one cache. No journal, no phase timing, no boot-index or text-index cache. Unproved decisions: that these are the files the stamp describes (`FootStamp.covers`, plus the covered index entries' hash and that they point inside the stamped objects -- the daemon's own three checks); that the stamp is written last, so an interrupted write is a miss next time; and that **it never writes while another process holds the store lock**, because that process is a daemon reading these tables -- it then answers `none` and the caller takes the loaded path. What it must establish is `Disk.RdTables.Written D ob lb`; every read's equality to the loaded one follows (`Foot.clientStore_agrees`, `Foot.clientPlan_eq`). The local-only `tablesTasks` substitutes `Disk.LocatedTasks.frames` for frame hashing, with unconditional `frames_eq` and IO equality `tablesTasks_eq`; its compiler bridge changes no table bytes, admission checks, busy-store rule or proof premise. Independent hashes use Lean's existing task pool, retain the shared input, and are collected in original order; small inputs remain serial. No new trusted primitive or axiom. `buildMeta_eq` and `build_eq_meta` share one compact scan of object keys and text IDs between the writer, ownership and monotonicity tables. `LocalTableMeta.writers_eq`, `owners_eq`, `mono_eq` and `scan_eq` are unconditional; the IO builder is equal to `build` for all inputs, retaining file bytes, checks, write order and error results. This adds no trust premise or table format. |
| `FootRead.headFilesFile`, `headFilesStampFile`, `headFiles` | The head's live files kept beside the mapped tables (C31-G7-mapped-indexes). `headSelected R []` decodes every change on main that writes the tree -- +1,567 MB and 9.6 s on a 1,175-landing clone of production, which is the whole of the mapped reader's memory -- and what its consumers want is one step on: the tree flattened, with its file inodes and their paths (2,423 entries, 94 KB here). The ops themselves are NOT kept: measured, `Disk.headTreeDataB` of the head's 10,897 tree ops is 177 MB, because each `Tree.Op` carries its causal past, and reading it back cost more than the fold it saved. `TreeK.flatten` is a merge and not a fold, so there is no tail to extend this over: the stamp names the store EXACTLY (both files' lengths and hashes and the store order's length, `HeadTreeStamp.coversExact`) and the table is written again whenever main moves. Payload first, then the checksum-framed stamp, so an interrupted write is a miss next time. Unproved decisions: that the files are the ones the stamp names (the same assumption as the writer tables' and the boot caches'), and that it does not write while another process holds the store lock. What it must establish is the premise of `Disk.headFilesTab_eq` -- that the table holds `Disk.headFilesOf R` -- and `Foot.showRdTab_eq` then says `mochi show` prints what the loaded state prints. |
| `FootRead.flatTabFile`, `flatTabStampFile`, `flatRows`, `flatTab` | The flat prefix table kept beside the mapped tables (C31-G7-mapped-indexes), so neither the daemon's first publish nor a local `workspace status` rebuilds `Foot.buildFlatTab`. The payload is the change it is keyed on (`main.back?`) and one row per live file: the inode, its path, and **`Option (List Nat)`** -- the file's flattened line ids, or `none` where the file has no flattening. The option is not decoration: an earlier payload carried `List Nat` and reported a conflicted file as an empty file, which the twenty-step loaded-vs-mapped differential caught on a conflicted path. Rows are built by `Foot.flatRowsAt R c files`, which reads `Foot.flatFileRd` for each file, so the premise of `Foot.RowsFor` holds by construction at the point of writing. Stamped exactly like the head-files table (`Disk.HeadTreeStamp.coversExact`: both files' lengths and hashes and the store order's length), payload first and the checksum-framed stamp last, and never written while another process holds the store lock. Unproved decisions: that the rows read back are the rows written, and the stamp's description of the store. What it must establish is `Foot.RowsFor` -- the live files with their flattenings for that change -- and `Foot.statusRowsB_eq` then says a status off the table is `statusKeyB`, which `statusKeyB_eq`/`statusB_eq` carry to the loaded state's own status; `Foot.flatTab_ok` says the same rows make a `TabI` satisfying `TabI.OK`. |
| `FootRead.textIndexFile`, `textIndex` | P5's mapped text index, **read** (C31-G7-mapped-indexes). `.mochi/footprint/text-index` is written and kept canonical by `Mochid.prepareFootTexts`; this reads it and never writes it, so a local command cannot change what a daemon would publish. Without it `Disk.textRead` answers each line id by `ownerOfA` -> the owning change -> `get c` -> a scan of that change's texts, and `rdDisk`'s object cache holds exactly one change, so a `workspace status` -- which reads every live line, their owners spread over the whole store -- decodes a change per line: measured over forty minutes on a 1,175-landing clone, 13.3 s with the index. What it must establish is `Foot.TextIndexWritten D (some tm)`, and it establishes it on the same standard as the daemon's own reuse path: `Disk.verifyTextBytes`, the exact streaming check, whose `verifyTextBytes_sound` gives `raw = encIx (textSpanRows D)` and the canonical cell count, plus the `< 256^8` cell bound read off that count and the `16 + 8 * count` size agreement the daemon rejects on. **No stamp is read**: a stamp is a hash and a hash does not establish canonicality (`prepareFootTexts` says so), and verifying outright costs 1.8 s for 1,599,080 texts. Unproved decisions: that the mapped file reads back the bytes just verified, and `Fits` for the cells of a payload that equals `encIx` of them -- the same two the daemon's accept path makes. `Foot.clientStoreTexts_eq` then says the client's reads with the index in front of them ARE `clientStore`'s, so every plan, status and read statement carries over unchanged, and `none` is not a failure: the line reads fall back to what they did before. |
| `mappedBytes`, `mappedLocal` | Which reader a local command takes -- **every** local command, agent commands included (C31-G7-local-mapped-default; `mappedAgent`, which asked for a flag and never decided by size, is gone). `--no-mapped`/`--mapped` or `MOCHI_MAPPED=0|1` decide it outright, otherwise the mapped reader is taken when `.mochi/objects` is at least `mappedBytes` (16 MB). A speed choice only -- below the threshold, writing the tables costs more than loading the store; `Foot.clientPlan_eq`, `clientPlanTab_eq`, `showLogRd_eq` and `showRd_eq` are about every store. Above it the loaded reader is not a speed choice at all: measured on a 1,175-landing clone under a 4 GB cap, `workspace new` with `--no-mapped` is KILLED and a workspace cannot be made, so `workspace status` and `land` cannot be reached either. What is still slow on the mapped reader is recorded on the board item, and `--no-mapped` remains the escape hatch. |
| `agentMapped` | An agent command on the mapped reads. Builds the reader (`FootRead.snapshot`), reads the same inputs `remoteAgent` reads for `--remote` (`agentInputB`), rewrites a resolve's `--read`s with `Foot.withFlagReadsRd` as the daemon does, and plans with `Foot.clientPlanTab` on the flat prefix table `FootRead.flatTab` reads -- `clientPlanTab_eq`: that plan is the daemon's loaded plan on the same store. Before planning it tries `Foot.wsNewLocal`, the local half of `Direct.wsNewPrefix`: a `workspace new NAME --base head` on a single head is answered from the same table by `Foot.checkoutActsTab` instead of flattening each of the head's live files, and `wsNewLocal_eq` says those actions are `runAOnF`'s -- the loaded command's own -- so they are performed directly rather than through a plan. `none` from it means the command is not that one, or main has more than one head, and the request is planned as before. It then performs `Plan.localActs`: the plan's server half (the event log) and then `Remote.clientActs` of its reply, which is how `Remote.agentPlan` splits a local command's own messages (`Foot.localActs_perm`: the two halves are a permutation of them, and `server_half_appendAfter`/`client_half_not_appendAfter`: the halves touch disjoint files, so performing one after the other reorders nothing). A plan with a batch goes through `runProc` entered at `.serve`, as `runProcA` does, after `waitLock` if another process holds the lock. `none`: the mapped reader declined and the caller runs `agent` as before. |
| `readMapped` | `mochi log` and `mochi show [PATH]` on the mapped reads (`Foot.showLogRd_eq`, `Foot.showRdTab_eq`: the actions `Fast.showLog`/`showView` give on the loaded state). `show --at N` is not here: it needs a past change's snapshot, which `Fast.needsFull` already loads by full replay for. |
| `waitLock` | With `storeBusy`, tries `tryLockStore` every 100 ms for `MOCHI_LOCK_WAIT` seconds (default 5); true once this process holds the lock. `pull` (which appends to the store) uses it before anything else. |
| `agentInput` | What `agent` reads for a command (the walk, `.mochi/base`, `.mochi/reads`, the clock), shared with `remoteAgent`. |
| `remoteToken`, `httpPost` | C18: the bearer token (`MOCHI_TOKEN`, else `~/.config/mochi/token`); POST bytes to a URL with `curl` (token through a temporary 0600 header file) and return the response body, or an error if curl exits non-zero. Only curl's exit status is trusted; the body is decoded and checked by the core. |
| `remoteAgent` | `CMD --remote URL` (`Remote.takeRemote`): reads the input as `agent` does, POSTs `Remote.encodeReq (.agent cmd inp)` to `Remote.endpoint URL`, first refuses a reply in another protocol version with `Remote.versionError` (proved: never for a reply of its own version, `versionError_encodeResp`; `pull` and `search --remote` do the same), then performs `Remote.clientActs cmd (decodeResp body)` (proved: exactly the local command's client messages, `client_performs`, if they stay in the workspace; otherwise a refusal), exit code by `codeOf`. |
| `bootRead` | Follows `walNext` from boot until it reports, performing each call with `sys`; returns `loadedOf`. A process of the protocol with no batch. |
| `pull` | `mochi pull [URL]`: array `PullStore.boot`, POST the existing empty-log pull request to `readEndpoint`, decode once with `decodeRespB`, then check the exact local log prefix with `PullClientB.finish` (`answer_eq_empty`, `exchange_eq`). A second array boot and `checkedStore` preserve the unchanged-store guard; its array buffers are released before validation (`makeChecked_eq`, `checkedStore_sizes`). `apply_eq` preserves the old frame checks, load errors, batch and messages through `Foot.bootScan` (`checkLoad_eq`). Append the accepted canonical framed arrays through `PullStore.commit`. The protocol version, endpoint and body cap are unchanged. |
| `PullStore.sysB`, `boot`, `commit` (`Mochi/Shell/PullStore.lean`) | The same syscall contract as `sys`, with read/write/append payloads kept as arrays; other calls delegate to `sys`. Boot/recovery and commit follow `Crash.ArrayWal.nextB`, whose calls and continuations equal `walNext` (`nextB_eq`, `runB_refines`). `loaded_eq` preserves the bytes reported at boot; commit supplies one batch and prints only after acknowledgement, as `runProc` does. Accepted batch canonicality certificates are erased; raw append bytes equal the original batch encoding. Existing lock, compiler/runtime, filesystem, retry, write and fsync assumptions apply; no new primitive. |
| `clone` | `mochi clone URL [DIR]`: refuses a `DIR` with a store, creates `DIR`, changes into it, runs `pull` (the boot creates the store), and on success writes `URL` to `.mochi/remote`. On failure it removes the store it made (and `DIR`, if it made it), so the same clone can run again. |
| `savedRemote` | Reads `.mochi/remote`. |
| `run` (C18 part) | Sends `clone`/`pull` to the functions above; if the arguments contain `--remote URL`, parses the rest with `Agent.parseA` and calls `remoteAgent`. `version` prints `Remote.versionLine`; `upgrade` calls `Shell.Upgrade.upgrade` (URL from `--remote`, else `.mochi/remote`, else `MOCHI_REMOTE`, else the canonical server). |
| `refusedOld` | Before `versionError` in `remoteAgent`, `pull` and `search --remote`: if `Remote.upgradeNeeded` (proved: true for every refusal a newer remote sends, `upgradeNeeded_refusal`/`upgradeNeeded_newer`; false for every reply of this version that is not a refusal, `upgradeNeeded_encodeResp`), prints the remote's words and `Remote.upgradeHint URL`, exit 1. For custom installations with `MOCHI_AUTO_UPGRADE=1` and no `MOCHI_UPGRADED`, it runs `upgrade` and records the new client in `rerun`. |
| `main` (rerun) | After `run` returns and the lock is released, if `rerun` is set: runs the new client with the same arguments, in the directory `main` started in, with `MOCHI_UPGRADED=1` (so it cannot upgrade again), and exits with its code. The refused request changed nothing on the remote, so running it again is the command run once. |

Also trusted, as for every Lean program: the Lean compiler and runtime, the
conversions `ByteArray.toList`/`List.toByteArray` at the shell boundary, and
`IO` primitives.

Not in the shell: everything under `spec/Mochi/Impl/` is pure Lean. Its
status is not uniform:

- **Proved** against `spec/Mochi/Spec`, `Lines`, `Tree` and `Store` (see
  `docs/plan-m1-core.md`): the codecs, object store, log framing, snapshots,
  flattening, the store refinement and the line diff.
- **The shell's contract, proved against:** `CliIO.Disk.perform` models what
  the shell does to the two files (append concatenates, write replaces).
  `load_init`, `load_snapshot`, `load_merge` and `reach_built` prove that the
  files `mochi` writes reload to exactly the state it computed, a store built
  by `mochi` commands; `show_file` proves `show PATH` prints the checked-out
  bytes. `parse`, `usage` and the `log` formatting are the CLI's syntax and
  output format, their own specification.
- **Untrusted by design:** `Workspace.lcsPairs` proposes an LCS; `validPairs`
  checks it before use, and correctness never depends on it.

The shell's `walk` output is checked by `Cli.wfB` (proved sound,
`CliInv.wfB_sound`) before a snapshot, so a malformed walk is refused, not
trusted.

## Read-set capture on Linux (C13 part 3; `docs/linux.md`)

| Entry | What it does | Logic of its own |
|---|---|---|
| `tools/linux/mochi-reads.c` | fanotify filesystem mark on the run root: for every open or read of a path under the root, by any process, prints `<pid> <o\|r> <f\|d> <path>`; prints `lost` for an event it has no path for | the prefix test "path is under ROOT/", and choosing `f`/`d` by `fstat` |
| `ReadHook.registerPid` (`spec/Mochi/Shell/ReadHook.lean`, called first in `main`) | appends the process's pid to `$MOCHI_READS_LOG.mochi-pids` | none |
| `ReadHook.capturedReads` | writes a barrier file under the workspace, waits until the capture logs it, then reads the workspace's start mark (`.mochi/start`) and the pid list, and passes them, the barrier's name and the whole log to `ReadCapture.sliceReadSet`; returns the read set and the barrier's name | the wait (10 s, then an error). Which lines count is proved, not shell logic: `ReadCapture.sliceReadSet` is exactly the paths read in the slice after the workspace's last start mark and before the barrier, by processes other than `mochi` (`mem_sliceReadSet`, `isSlice_unique`, `sliceReadSet_sound`; it is contained in the whole-log `readSet`, `sliceReadSet_sub`). The start marks are written by the core: `.mochi/created` at `workspace new`, and a landing records its barrier in `.mochi/start` only if it landed (`Agent.checkoutActs`, `Agent.landWith`) |
| `tools/linux/build.sh` | clean-checkout build: gcc if missing, elan, the pinned toolchain, `lake build` | none |

Trusted about the kernel: fanotify reports every `open` and `read` under a
filesystem mark, in order per group (the barrier relies on this), unless its queue
overflows, which the capture logs as `lost` (`tools/revalidate.py` then records no
evidence; the landing's read set skips the line, so it can miss a read); `stat` without
`open` is not reported; a file mapped with `mmap` reports its open but not its
reads, which is why the read set counts opens.

## Known gaps in the `mochi` shell

- Every command runs the store protocol (`spec/Mochi/Crash/`): T10 and
  stability hold of everything the CLI reports (`cli_t10`, `cli_t10_stable`),
  and a command's output is printed only once its change is durable. A torn
  tail or a leftover `dirty` marker is recovered by the next command.
- `init` no longer empties an existing store (it boots it); `Cli.run .init`'s
  writes describe its effect only on a directory without a store.
- The model's assumptions are trusted (`spec/Mochi/Crash/FS.lean`), including
  that a failed `fsync` of the parent directory does not drop the pending
  `mkdir .mochi`.
- **One process at a time.** The crash model runs one process of the store
  protocol at a time (`Node.lean`), and the shell takes no lock. Concurrent
  `mochi` processes on one store lose acknowledged changes: two simultaneous
  `mochi snapshot`s both print `change 1 landed` and exit 0, and afterwards
  `mochi log` fails with `duplicate change 1`
  (`tools/linux/concurrent_store_check.sh`, 2026-12-06 on the Hetzner box).
  C13's concurrent landing (part 6) needs the store protocol serialised, for
  example by an exclusive lock held for the duration of one store process and
  never across an agent's turn.
- The checkpoint is written only after the command's batch is acknowledged,
  so it never covers records that are not durable. `runC_refines` (`CReach`)
  models crashes of the checkpoint, not recovery of the log; that composition
  rests on this ordering in `runProc` (shell logic, not a theorem), and the
  writer and the store protocol are proved separately (`ckpt_atomic` assumes
  `.mochi` is durable, `CkWF.dir`).
- Symlinks are followed by `readBinFile`; special files are skipped.
- The lock is advisory (`flock`): only `mochi` processes respect it. It is
  released when the process exits, however it exits. It is also held on the
  **open file, not on the name**: a `.mochi/lock` that someone removes -- a
  leftover file looks stale, and deleting it is the obvious thing to try --
  stops excluding anyone, because the next `mochi` creates a new file at the
  same name and locks that. Two `mochi pull`s then appended the same records to
  one clone and left it unloadable ("duplicate change 1175", C27-R-pull-race).
  Detected, not prevented: the holder writes a mark into the file it locked
  (`lockMark`) and a command about to append checks it (`stillLocked`).

### THE APPEND OBLIGATION (C27-R-pull-race)

**What the shell owes the core, and the one gap behind that bug.** Every write
command validates its batch *before* the append -- `pullApply` loads the whole
appended store (`PullClientB.accepted_loads`: an accepted batch is one whose
append loads, and a store that loads holds no change twice, since `Foot.sstep`
refuses a repeated `submit`), and `landChecked` extends the state with its own
actions -- but no theorem says the bytes that end up in the files are those
bytes. The shell chooses the offsets, so this is an obligation, not a theorem:

> For a batch `b` accepted on the store's bytes `lo`, `ll`, after the command
> returns `.mochi/objects` holds exactly `lo ++ b.objs` and `.mochi/log` holds
> exactly `ll ++ b.recs`, and no other process appended to either file between
> the read of `lo`, `ll` and those writes.

The model side of it, over the existing spec (`Remote/PullClientB.lean`), is:

```lean
theorem accepted_loads (lo ll : ByteArray) (r : RespB) (batch : BatchB)
    (h : (apply lo ll r).1 = some batch) :
    checkLoad (appendShared lo batch.objs) (appendShared ll batch.recs) = .ok ()
```

which is proved; the obligation above is what pairs with it, and what the
runtime checks now stand in for:

| check | when | `spec/Mochi/Shell/AppendCheck.lean` |
|---|---|---|
| the lock we hold is still `.mochi/lock` | before the append | `Main.stillLocked`, `lockMarkIs` |
| the tail of each file is exactly this batch's frames | after the append | `appendedIs` (bounded: it maps the files and compares only the tail) |
| the store loads, or the files go back to the lengths they had | when the tail is something else, or the batch is not in the shell's hands (the recovery path) | `loadsOrRollback`, `appendedLoads`, `rollbackTo` (`truncatePath`) |

`tools/remote/pull_race_test.sh` is the regression: two pulls on one clone and
two local lands on one store, each with `.mochi/lock` removed under them, and
the store must still load afterwards. It fails on the code before this check
("duplicate change 2"). The spec family's C5 (`coord/C27-R-spec-family.md`,
owned by `tests`) is the model half of this same joint obligation; neither half
is the whole.
- `mochi checkout` and `land` write workspace files and `DIR/.mochi/base`
  through `perform` (`write`, `mkdir`). The core refuses to emit a write that
  names a store file (`Agent.safeWrite`), so these never change the store
  (`checkout_neutral`, `conflicts_neutral`, `land_store`).

## `mochid` (`spec/Mochid.lean`, C18; `docs/mochid.md`)

Socket activation dispatches the additive CLI GET routes before the original
`Http.route`, just as `serve` does. `Remote/CliGet.lean` supplies a proved
read-only plan (`plan_readonly`) and forwards the existing `LogAll`/`CliRead`
HTTP bytes without an extra encoding (`render_plan`). `reply_cached_eq`
equates it with the loaded daemon's replies under the existing live-path cache
agreement; `cliLogTarget_eq` in `Mochid.lean` equates the log route parsers. The plan
runs through `interp`/`pInit` under the store lock, so WAL recovery precedes
the reply. HTTP I/O and dispatch remain trusted shell. Existing forge history
and blame use their unchanged routes. `tools/remote/cli_get_modes_test.py`,
called by `remote_test.sh`, compares status, headers and body bytes across
both modes, including empty logs, merge rows, JSON and missing-file errors.

| Function | What it does |
| --- | --- |
| `readRequest` | Reads one HTTP request from stdin: byte by byte until `Http.headEnd` finds the blank line (at most 64 KiB), `Http.parseHead` for the head, then exactly `Content-Length` bytes (at most 1 GiB). Malformed, oversized or short requests get a 400/413 response. |
| `send` | Writes response bytes to stdout and flushes. |
| `interp` | Interprets the proved machine `Remote.pNext`: `call` → `sys`; `emit`/`recv` → continue; `deliver p` → `performAll p.server`, then send its encoded reply; `fail r` → send `r`, exit 1; `done` → exit 0. The default encoder remains `Http.render route`; the additive diff-basis endpoint uses `WorkspaceDiff.basisResponse` for its binary payload and a proved batchless plan. When to reply (only after `ack` for a batch, `deliver_acked`) is the machine's. |
| `main` | `readRequest`; `Http.route`; for routes without a request, sends the response at once; rejects land/resolve files through the proved `Remote.TextGate.refusal` before taking the store lock or entering the store protocol; refuses if there is no `.mochi`; otherwise takes the store lock (`lockStore`), reads the checkpoint `.mochi/head` and the clock, runs `interp` with `mk` = `Remote.plan now ck req` from `Remote.pInit`, and releases the lock. `GET /api/cli/diff-basis/N` instead runs the proved read-only `WorkspaceDiff.basisPlan` through that same process machine and lock. |

The source-text admission rule is pure Lean in `Mochi/Search/NoSorryText.lean`
and `Mochi/Remote/TextGate.lean`. `fileCheck_eq_scriptFileRule` equates the
accumulator implementation with the recursive transcription of
`tools/no_sorry_text.py`, including universal newlines, comment/string erasure,
Unicode token boundaries, first-match search, and the script's admit-identifier
exception. `fileFinding_utf8` connects decoded bytes to that rule;
`findingB_eq` and `refusalB_eq` cover both request representations.
`guard_rejected` gives no batch, no server actions and the refusal reply.
The shell's early return before invoking the protocol remains trusted shell
control flow, exercised by `tools/no_sorry_text_server_test.py` in both modes.

The same rule runs on the local client (C31-R-textgate-scope):
`Mochi.Shell.TextGate.check` reads the project's `.mochi/textgate` and, when it
says `scope written`, the base dictionary in `WS/.mochi/status-basis`, and hands
both to `Remote.TextGate.refusalSet`/`refusalSetB`. What is trusted there is
only the reading: an absent, oversized, undecodable or foreign-URL file gives
`none`, which widens the check to every supplied file rather than narrowing it
(`scopedFiles_noBasis`). `refusalSet_default` equates the default setting with
the server's gate, `findingFor_sound` that a scoped refusal is one the full
check makes too, and `findingFor_written_complete` states what `scope written`
assumes about the base -- that its own files are clean. The two local early
returns, in `agent` and `agentMapped`, are the same trusted shell control flow
as the server's, exercised by `tools/textgate_local_test.sh` and
`tools/textgate_scope_test.sh`.
Unicode word/space ranges are pinned to CPython Unicode 16.0.0 and checked
at every code point by `tools/no_sorry_text_test.py`; Python itself is not
part of the Lean proof. Invalid UTF-8 Lean source is refused explicitly
(the script reads invalid bytes with replacement instead).

Trusted around it: systemd socket activation (one process per connection,
the connection as stdin/stdout, cwd `/srv/mochi`, user `mochi`), Caddy (TLS
for mochi.kirancodes.me; refuses `POST /api/v1` without the bearer token;
forwards `/api/*`), and `mochi-after-land` (unverified mirror glue: runs
`mogi export`, whose result is checked by `exportCheck_sound`, chains the
exported tree onto `mochi-main` with `git commit-tree`, pushes, rebuilds the
forge page). `tools/remote/inetd.py` is a test harness, not shipped.

### `mochid serve`: the daemon (C18 daemon)

| Function | What it does |
| --- | --- |
| `worker` | Interprets the proved daemon machine `Remote.dNext` with `mk = Remote.planOn` on one thread. `call` → `sys`; `emit`/`recv` → continue; `wait` → take the next landing job from the queue, set `planning` (start time, resident memory), compute the next state (which computes the plan) on its own task, then clear `planning`. For a landing (`planSnapT` names its state) the plan is computed in a forked child under its own caps (below) and the machine is stepped with it as a constant planner (`waitStep_const`); `--plan-in-process` plans in the daemon as before. If that took longer than `landHardMs`, it answers "not landed" and stays at the waiting state, which is the machine without that step. `publish S` → set the snapshot reference; `deliver p S` → `performAll p.server`, set the snapshot, finish the line/flags tables, publish the complete read bundle, then answer the job with `Http.render`; `refuse r` → answer the job with `r`; `done` → answer, exit 1 (systemd restarts; boot recovers). It never chooses when to reply: replies come from `deliver`, after `ack` for a batch (`daemon_acked`). |
| `handle` | One connection. Reads the head with `recvBy` (by `headMs`, at most `headBytes`), `Http.parseHead`, `checkHead` (411/401/413 before any body byte), `admit` (503 when the class is full), then reads exactly `Content-Length` body bytes by a deadline (`bodyGraceMs` + length / `bodyRate`). `Http.route`/`reqOf`, then `Remote.TextGate.refusalB` checks supplied land/resolve source bytes before queueing or planning; an accepted agent request on the landing route goes to the worker's queue and waits for its answer; anything else is `serveRead`. |
| `serveRead` | Takes the current snapshot, computes `Http.render rt (planOn now req S).reply` on its own task, answers it, or `503` at `readSoftMs`. The read slot is held until the computation ends. |
| `watchdog` | Every 100 ms. A landing still being planned in the daemon (in-process: `--plan-in-process`, or no child could be forked) past `landHardMs`, or whose resident memory grew by more than `landMemBytes` (Linux `/proc/self/statm`; none on macOS), is answered "not landed", and the daemon exits 75. Such a landing has had no system call of its own: the cap applies only while `planning` is set, before the machine is stepped on the plan. A read running past `readHardMs` also makes it exit 75. A stop is a crash for T10 (`daemon_run`), so acknowledged landings survive and the restart rebuilds the cache (`daemon_snaps`, `restart_extends`; checked by `daemon_crash_test.sh`). |
| `acceptFoot`, `serveFoot` | The store lock covers boot, service and drain. After the first publication, `c/mochid_socket.c` opens or validates a listening socket on 127.0.0.1. The systemd fd store holds the same listener across stop, backup and start. SIGTERM stops acceptance on enrolled units. The handler closes before releasing its slot, and exit waits for the last writer turn. See [handoff](../tools/site/mochid/handoff/README.md). |
| `recvBy`, `readHeadBy`, `readBodyBy`, `sendClose` | Dedicated handler threads poll to the receive deadline. The C shim sends through short writes with a 120 s send idle timeout, then shuts down the client write side. |

C27-R-child-start: `Mochi.Remote.BootT` supplies proved-equal array-based
boot transitions (`dNextT_eq_bootT`, `SnapT.boot_eq_bootB`);
`Mochi.Crash.walBootNext_eq` preserves every WAL call, continuation
and observation. The worker may take the clean-boot continuation directly
(`fastBootNext_sound`): its existing `emit` branch discards that internal
observation, so the frame lists need not be allocated. This does not skip
audit events or any syscall. No new foreign primitive or runtime assumption
is introduced.

Trusted around it: POSIX sockets, systemd descriptor passing, libuv timers, Lean's tasks, `Std.Mutex` and
`IO.Ref`. The snapshot reference holds an immutable value, so a reader sees
one whole snapshot. Also trusted: systemd (`mochid.service`: `Restart=on-failure` (D5: back after a crash or a reboot, not after a deliberate stop),
`MemoryMax` as a backstop), and Caddy as above, including its own header
timeouts in front of the daemon's. Token comparison is plain string
equality.

The loaded hot daemon's initial replay now also returns certified flag rows
(`Remote/BootRowsOnce.lean`). `loadRowsTreeB_state` and `bootSnapshotRows_eq`
prove the exact old loaded snapshot; `fastBootArraysRows_eq`,
`fastBootNextRows_eq` and `dNextRows_eq` prove the old clean/fast/recovered boot
continuations on every input. `BootRowSeed.correct` ties the rows to `loadRows`
on that snapshot's exact bytes. The shell installs this seed in the existing
flags cache before publication, using the same log stamp/render/readback rules
as `rowsFor`; the first refresh reuses it instead of loading a second state.
Only the cache handoff and existing filesystem operations remain shell work.
Requests, commits, non-hot boot and recovery protocol actions keep their old
values. No new trusted file, axiom, FFI or unproved algorithm is introduced.

C27-R-lane-deadline: accepted current-generation plans retain the old prepared
planner and machine step (`retryValue_eq`, `retryValue_step_eq`,
`ReplanDeadline.accepted_eq`). Commit retries get at most min(landHardMs,10,000ms),
use only ready published flags, and run checkout, resolve preparation and reload
fallbacks inside the existing bounded child. Missing flags, a failed child start,
or an invalid candidate cause refusal before any plan enters the WAL. Ordinary
attempts keep their existing memo transport. No stale allocated batch is reused.

One absolute deadline covers every child phase, parent preparation and packet
decoding; each child receives only the remaining budget. Only the actual native
child is exempt from the parent watchdog. An uninterruptible parent computation
still uses the existing fail-closed exit75 contract, sampled every100ms. Its
refusal is claimed atomically against a live attempt and carried through attempt
retirement, so a late result cannot be committed after refusal. A retired plan
cannot be refused by a stale watchdog sample. Queue time remains excluded.
`expired_no_step` and `unavailable_no_step` establish no machine transition for
those refusals; clocks, scheduling, SIGKILL and the faithful pipe remain the
existing shell/transport boundary. Explicit `--plan-in-process` retains its
watchdog/exit policy. No new trusted primitive, axiom or specification is added.

### `mochid serve`: plans in a forked child (C27-D-overcap; `spec/c/mochid_fork.c`)

A landing whose plan goes over the time or memory cap fails alone: the request
is refused with the cap reply ("the server kept running"), nothing of it is
written, and the daemon keeps serving. Before this, the watchdog stopped the
whole daemon (exit 75, back in about 30 s).

| Function | What it does |
| --- | --- |
| `mochid_plan_child(f, cap, ms)` (`spec/c/mochid_fork.c`; `planChildRaw` in `Mochid.lean`) | `fflush`, `pipe`, `fork`. The child applies `f : Unit → ByteArray`, writes `[8-byte little-endian length][8-byte little-endian memory used][bytes]` to the pipe and `_exit`s (`_exit 4` if a write fails). **The second header field is the child's own measurement of its private resident memory, taken at the moment its result is complete** (C31-R-childcap-fast): sampling alone cannot see a FAST child, because the first probe is at about 0 ms when `fork` has left every page shared copy-on-write and the private total is near zero, and a plan finishing inside the next 100 ms is never probed again -- on a 32-core box a plan completes in about 117 ms and a 1 MB cap did not refuse it. A check at delivery cannot save it either, since by then the child has exited and `/proc` is gone. The figure is an upper bound that is exact whenever the cap decision needs it to be: statm's resident total when that is already within `cap` (private can only be smaller), and the exact `smaps_rollup` figure otherwise. The parent refuses the plan with status 5 when it exceeds `cap`, before accepting the bytes and before the short-write test, so a fast over-cap child is reported as the memory cap and not as a dead child. **The memory cap is what the child has used, not what it has reserved** (C27-R-childcap): the parent reads the child's private resident memory from `/proc/PID/smaps_rollup` (`Private_Clean` plus `Private_Dirty`, times 1024, with `open`/`read`, no stdio; inherited anonymous shared pages are excluded until COW) with 100 ms between completed probes while it `poll`s, independently of pipe readiness, and `SIGKILL`s it past `cap`. A readable bulk reply does not trigger a probe for each chunk; each poll is bounded by the next probe and the hard deadline, recomputed after a potentially slow probe. `RLIMIT_AS` is still set in the child, at its size now plus **eight times** `cap`, as a loose guard against a runaway reservation only — it used to be the cap itself, which refused children for reserving: the daemon and its planning children were measured at 23,430 MB of address space against 4,533 MB resident. The parent `poll`s until EOF or `ms` after entering the shim (including pipe setup, fork and closure release), `SIGKILL`s the child past `ms`, reaps it (`waitpid`, made again on `EINTR`), and returns status 0 with the bytes only when the child exited 0, reported memory within `cap`, and wrote exactly the announced length; 1 past the time cap; **5 past the memory cap**; 2 when it ended otherwise — a crash, a non-zero exit or a short write, **which is not the cap** and which the old code reported as the cap; 3 when no child could be started (the default write planner refuses, with no in-process fallback). |
| `planChild` (`Mochid.lean`) | Sets `inChild` (the watchdog leaves the planning cap to the child meanwhile), calls `planChildRaw` with `f = encodePlan (mk now req S0)`, decodes status 0's bytes with `decodePlan`; a status 1, 2 or 5, or bytes that do not decode, is a refusal and the machine stays at its waiting state, which is the machine without that step. Status 2 and undecodable bytes are logged as what they are rather than as the memory cap (C27-R-childcap). |

Trusted: (1) the child computes `f ()` as the parent would: `fork` copies the
parent's values; the child runs one thread and the plan needs no task, lock or
descriptor another thread holds (a child that blocks anyway is stopped at `ms`);
(2) the pipe carries the bytes unchanged. Proved on top
(`spec/Mochi/Remote/PlanChild.lean`): `decodePlan_encodePlan` (the parent gets
back exactly the plan the child computed) and `waitStep_const` (stepping
`dNextT` with that plan as a constant planner equals stepping it with the
planner), so the daemon machine's theorems hold unchanged. Cost: the fork
(page tables of the daemon's mapping; pages either side writes while the child
runs are copied) and encoding the plan; measured in `docs/mochid.md`.
Checked by `tools/remote/limits_test.sh` (time cap; memory cap on Linux; the
in-process stop still there with `--plan-in-process`).

## `mogi` (`spec/Mogi.lean`)

| Function | What it does |
| --- | --- |
| `gitText` | Runs `git -C <dir> <args>` and returns its stdout as text. Used for `rev-parse --show-object-format` and `rev-parse <rev>^{commit}`. |
| `gitBatch` | Runs `git rev-list --objects --no-object-names <args> \| git cat-file --batch` through `sh` and returns stdout as bytes. |
| `readBytes` | Reads a file as bytes; an absent file reads as `[]`. Used for `.mochi/objects` and `.mochi/log` with `--mochi`. |
| `readArr` | Reads `.mochi/head` as a `ByteArray` (`IO.FS.readBinFile`, no conversion); an absent file reads as empty. |
| `perform` | Performs one `Cli.Action`, exactly as `mochi`'s `perform` does (stdout, stderr, mkdir, append, overwrite, and C13's `appendAfter`, `rmtree`, `exit`). |
| `lockStore` | As `mochi`'s: an exclusive `flock` on `.mochi/lock` while `mogi export` reads the store files. |
| `gitFastImport` | Runs `git -C DIR fast-import --quiet --force` with the core's stream on stdin; true if git exits 0. What git writes is checked afterwards, not trusted. |
| `exportMain` | `mogi export` (C13 part 5): reads `.mochi/objects` and `.mochi/log` under the lock, gets `main`'s files from the core (`Export.exportFiles`), the object format with `gitText`, the clock (commit time), runs `gitFastImport` on `Export.fastImport`, asks git for the branch's commit (`gitText rev-parse`), reads that commit's objects back (`gitBatchCommits`), and prints the result of `Export.exportCheck` (proved: `exportCheck_sound`). |
| `main` | Sends `export ...` to `exportMain` (`Export.parseExport`). Otherwise calls `parseArgs` and the functions above, then `runImport` (prints the report) or, with `--mochi`, `runImportMochi` (performs its actions); sets the exit code. |

Nothing these return is trusted. `runImport` (proved core,
`spec/Mochi/Git/Mogi.lean`) parses the batch stream itself and files every
object under the hash it computes (`verified_ofBatch`), so wrong or malicious
output from git can only make objects missing. Parsing the format and commit
names (`HashFn.ofFormat`, `unhex`) also happens in the core.

Also trusted, as for every Lean program: the Lean compiler and runtime, the
`git` and `sh` binaries' exit behaviour (not their output), and the C
implementations behind `ByteArray`, `Std.HashMap` and `IO`.

## Lean facts in process (C17; `docs/proof-plan-c17.md`)

Mochi imports Lean as a library and runs the elaborator on the repository it
is storing. `spec/Mochi/Shell/LeanFacts.lean` is the only part that does.

| Entry | What it does | Logic of its own |
|---|---|---|
| `elabMod` | Elaborates one module's *text* with `Lean.Elab.runFrontend`, imports resolved from the olean cache earlier modules wrote, and writes its olean. Sets `enableInitializersExecution` first, because `withImporting` clears the flag when it returns | none; the order comes from `Facts.order`, which `Facts.ordered` checks |
| `projectWhere`, `project`, `ownDecls` | For every constant of an environment, calls the proved `Facts.ofConstWith`/`ofGeneratedWith`/`ofImportedWith` with its name, kind, type, value, source range and the module it came from | choosing a repository path (the module is one of the repository's) over none, and which of the three constructors applies |
| `refNames` | A constant's references without duplicates. A performance measure only: the graph reads references by membership (`Facts.uses_congr_refs`), so no answer depends on it | none |
| `importedBase` | Imports the toolchain modules `Facts.externalImports` names and projects them once | none |
| `elabSlice`, `elabUntil`, `elabOwn`, `rawOfFiles` | Elaborate the repository, or part of it, in the checked order. `elabUntil` stops once `rssAnonMB` passes a budget and reports where to resume, which is what bounds a full extraction: each `importModules` reads its modules' compacted regions into anonymous memory that Lean never returns (about 570 MB per import, measured in `tools/lean/import_leak.lean`), and `Environment.freeRegions` is unusable once anything has elaborated | the budget check, which only decides where one process stops |
| `rawShared` | Elaborates every module on one accumulating environment, so the toolchain is imported once (3.5 MB per module instead of 570). **Not usable on a repository that trips Lean's one-module-per-environment invariant**: skipping a module's header loses `import all`'s access to private names, and Lean panics in `AsyncConsts.add` on duplicate normalised private names. It reports which modules errored; `factscheck shared` diffs its facts against the faithful path. `leanfacts` does not use it | none |
| `rssAnonMB` | Anonymous resident memory from `/proc/self/status` | none |
| `readRaw`, `readGroup` | Read the whole report off the oleans: the inner modules and the toolchain in one import, then each of `Facts.rootModules` in its own, because two `lean_exe` roots both declare `main` and cannot go into one environment | the grouping, which only decides what is imported together |
| `rawIncr` | The incremental pass: reuses the first cache entry that is `Facts.ModCache.freshIx` for a module (the index form of the core's rule, proved equal to it by `freshIx_of`) and elaborates every module without one. The index is built once and extended by `Facts.ixAppend` per module (`ixAppend_get`: it answers as `ifaceIx` of the report so far), and the report is assembled once at the end, in `incrFrom`'s order | none |
| `mergeCache` | The cache kept after a pass: this pass's entries, then the old ones, without repeats and with at most `LEANFACTS_CACHE_VERSIONS` (default 4) versions of a file, so main's and each workspace's version of a module are all remembered. Any sublist of an honest cache is honest | which entries are remembered, which only costs re-elaboration |
| `FactsBase.importedBaseCached` (`spec/Mochi/Shell/FactsBase.lean`) | `importedBase`, kept on disk (`.mochi/facts-cache/base-*.bin`) and reused while the environment is the one it was computed in: the key is this executable (path, size, modification time), the imports (sorted, so the order files were listed in does not matter), and every module of the import closure with the `.olean` it resolves to now and that file's size and modification time. A file whose key or checksum differs is ignored and the base projected again; a written file is read back and compared with the projection before it is kept | the key, and the byte codec (`encodeRaw`/`decodeRaw`), checked by reading back on every write |

Trusted about Lean: that `runFrontend` elaborates a module as `lean` would,
that `Environment.constants` holds exactly the constants it elaborated, that
`declRangeExt` reports where each was written, and that elaboration is
`Facts.ElabLocal` — what it reports for a module is determined by the
module's source and the interfaces of the constants its report refers to.
`ElabLocal` is a hypothesis of `Facts.incrRaw_eq`, not an axiom: without it
the incremental report is simply not claimed to be the full one.

Trusted about the file system, for the base cache only: that an `.olean` with
the same path, size and modification time as when the base was projected has
the same contents. That is what `make` and Lake's own mtime checks assume; in
the E2 environment the packages are root-owned and read-only. Without the
cache file (or with `LEANFACTS_NO_BASE_CACHE` set) the base is projected from
the imports every time, as before. The repository's own modules are never
taken from it.

## Statement nodes from `.olean` files (`spec/Mochi/Shell/Olean.lean`)

| Entry | What it does | Logic of its own |
|---|---|---|
| `moduleConstants`, `repoNodes` | Read each repository module's constants with `Lean.readModuleData`/`readModuleDataParts` (the public `.olean`, `.olean.server` and `.olean.private` together under the module system) and call the proved `Facts.Fp.nodeOf` on each | choosing the private part, which holds every constant with its body |
| `repoSorries` | The written declarations that depend on `sorryAx`, through any of the repository's constants, from the same `.olean` files (`ConstantInfo.getUsedConstantsAsSet`). Display only: the forge's counts. No gate or verdict reads it. |
| `freshBuild` | `lake build --no-build` in the workspace: Lake's verdict that nothing would be rebuilt (exit 0) | none (Lake's) |
| `envKey` (`FactsBase.envKeyOf`) | The environment the nodes are relative to: the base file's key, re-checked against every imported `.olean` now | the key |
| `encodeNodes`, `decodeNodes`, `writeNodes` | The nodes file (`.mochi/nodes`, `WS/.mochi/nodes`), read back before it is kept | the codec, checked on every write |
| `repoRaw`, `declLines` | The repository's declarations as `RawDecl`s, for the facts P1-P3: each module's constants (`Facts.ofConstWith`/`ofGeneratedWith`, as the elaborator's `ownDecls`) with source lines from the module's `declRangeExt` entries | reading the entries (an `unsafeCast` of the extension's saved entries); `factscheck olean` checks the facts against the elaborator's (PFR: 526 of 526) |
| `statementCheck` (`Main.lean`) | `mochi land` with the policy on and `MOCHI_LEANFACTS` set: runs `leanfacts . statements WS [$MOCHI_LEAN_BUILDS/WS]`, and `leanfacts . write-all WS` when it exits other than 0 or 3, before reading the gate's files | which command runs; the verdict is the core's (`gateVerdict`, `withFp`) |

Trusted: that the `.olean` files a fresh Lake build left are what Lean
elaborated from the workspace's sources (with BUILT, the build's sources are
checked to be the workspace's Lean files), and that imported constants never
mention the repository's (an import cannot see its importer), so giving them
no node on either side loses nothing when the environment is the same. Not
trusted away: the `.olean` files are written by whoever ran the build, in E2
the agent; a forged `.olean` could hide a change from this check (it could
not hide it from `leanfacts`, which elaborates the sources). E2 therefore
passes BUILT, a build the harness made from the workspace's files, and never
reads the agent's (PREREG amendment 2026-12-09). `factscheck olean` checks
the reader against the elaborator.

## Lake's import graph (C15b; `docs/proof-plan-c15b.md`)

`tools/lake_imports.py WS` writes `WS/.mochi/imports`, which `mochi land` reads
as the import graph of the workspace (`Input.imports`). Everything `land` does
with it is proved (`Agent/BuildGraph.lean`: `mem_importClosure`,
`graph_flagged`, `land_graph_sound`); the graph itself is trusted.

| Entry | What it does | Logic of its own |
|---|---|---|
| `lake query +M:imports --json` | Lake's direct imports of module `M`: the modules Lake builds `M` against | none (Lake's) |
| `tools/lake_imports.py` | Finds each Lake package of the workspace (a directory with a lakefile), names every `.lean` file but the lakefile as a module (`A/B.lean` is `A.B`, Lake's default source layout), asks Lake for each module's imports, and maps each imported module back to its file. Lake's `imports` facet omits modules from outside the workspace (Lean's own, `Std`, dependencies), so every module also gets the package's `lake-manifest.json` and `lean-toolchain`, which pin them | the module-to-file map (a package with a non-default `srcDir` would be mapped wrong: its modules' files would not be found and the graph would miss edges), and the two pin files |

Since C15b's header graph (multilean, 2026-12-10), `mochi land` reads the graph from the workspace's headers when
there is no `WS/.mochi/imports` (`Agent/HeaderGraph.lean`, `headerGraph_cover`: every module
named after `import` is an edge). That adds no new trust: the header reading is
`BuildCache.importsOf` (C15a, above: a superset of a file's imports when each is written
`import M` with whitespace around), and it shares `lake_imports.py`'s module-to-file map
and its `srcDir` limit. `tools/header_graph_check.sh` compares it with Lake's graph.

Trusted about Lake: that a module's imports are a function of its file (its
header), which is the hypothesis `hagree` of `land_graph_sound`, and that the
build uses exactly the imports the facet reports. The graph is written by the
agent's side and sent with the landing; a wrong or missing graph only weakens
the read set (fewer stale flags), never changes what lands.

## `leanfacts` (`spec/LeanFacts.lean`)

| Function | What it does |
| --- | --- |
| `readBytes` | Reads a file as bytes; an absent file reads as `[]`. Used for `.mochi/objects` and `.mochi/log`. Unlike `mochi search`, `leanfacts` does not run the store protocol: it reads the two files as they are, so a torn tail is reported as a load error instead of being recovered. |
| `sysroot` | The Lean toolchain to elaborate with: `LEAN_SYSROOT` if set, else `lean --print-prefix`. The override matters because `leanfacts` runs in the store's directory, where elan would otherwise pick the default toolchain and not the one the binary was built with. |
| `graphOf`, `elabFacts` | Runs the elaborator (`rawIncr`) on the repository's Lean files and builds `Facts.Graph`. `elabFacts` reads the incremental cache from `.mochi/facts-cache/cache.bin` and writes it back (`Facts.parseCache`/`renderCache`, a proved round trip); an unreadable cache is empty, which only costs re-elaboration. |
| `walkWs` | Every `.lean` file under a workspace (`.mochi` and `.lake` not entered), as `mochi`'s `walk` does. A workspace's facts come from its files, not from the store: the agent's edits are not in the store yet. |
| `write` | `leanfacts DIR write` elaborates `main` and writes `.mochi/facts`; `leanfacts DIR write WS` elaborates workspace `WS` and writes `WS/.mochi/facts`; `leanfacts DIR write-all WS` does both in one process, reading the imported base once and computing `main`'s `factsOf` on a task while the workspace elaborates (a pure function, so where it runs changes nothing). Each is `Facts.renderFactsFile` of the proved `Facts.factsOf` and the change the facts are labelled with (`main`'s tip, or the workspace's base from `.mochi/base`). These are the gate inputs `mochi land` reads; nothing else writes them, and `facts_eq_f_log` is why any agent can recompute and check them. |
| `gate` | `leanfacts DIR gate` recomputes the gate for the last landing exactly, from the store: the Lean files of `main` without the landing and of the head (the proved `Facts.gateSources`), elaborated, through `Facts.gateVerdictAt`. Prints the verdict, exits 3 if flagged, and leaves `main`'s facts in `.mochi/facts` for the next landing. |
| `sorriesMain` | `leanfacts sorries BUILT OUT MODULE...` writes `Shell.Olean.repoSorries` of those modules as JSON, with the files it covered. Refuses (exit 4) when Lake says the build is not current. Display only. |
| `main` | Loads the store with `Fast.FState.load`, takes the Lean files from C9's `Search.fastSource` (`facts_twin`: the source the log replays to), and prints the answer of one proved query: `facts`, `obligations`, `axioms`, `deps`, `uses`, or the P1-P3 `gate` report between two landed changes. Read-only: it writes nothing but the olean cache under `.mochi/facts-cache`. |

## Wasm read side (spike, `spec/MochiWasm.lean`; `docs/wasm-spike.md`)

Not shipped: a spike that runs the read side in the browser. If it ships,
these entries are its shell.

| Function | What it does |
| --- | --- |
| `MochiWasm.load` | `Main.forge`'s load: `loadCB` on the checkpoint and the log without the objects, again with the objects if it answers `needObjects` (`loadCB_eq`: it is `loadC`). Unproved decision: a second `needObjects` is reported as an error. |
| `MochiWasm.session`, `wIndex` | Keep `Thin.srcOfT st` and `ownerIx` of it for later queries. Each answer is `answerIx src ix q`, as `serveSt` computes it; `serveSt` is a pure function of the state, so a cached session prints what one `mochi forge` process per query prints (`serveC_eq`). |
| `MochiWasm.query`, `wQuery` | Splits a query at tabs: `forge Q...` runs `Forge.Api.parseQuery` and prints `Wire.encode (answerIx ...)` plus a newline (as `mochi forge`); `search Q...` runs `Search.parseQuery` and `Search.answer` on an index built once per session from the loaded state, `Index.build (fastSource st st.headView)` (as `Search.run`), and concatenates the `out` bytes (an `err` becomes `error: ` and its text). |
| `MochiWasm.ckpt`, `wCkpt` | The checkpoint `mochi` writes for the loaded state, `ckptActsB ckptEvery st objLen logLen (lastFrameOf log)`; used only to produce a test checkpoint. |
| `wLoad`, `wUnload`, `stRef`, `sessRef` | One global loaded state and session behind the C/JS entry points. |
| `spec/c/mochi_wasm.c` | `mochi_js_*`: copy JavaScript's bytes into a `ByteArray`/`String`, call the Lean exports above, copy the result out. `mochi_w_peak`/`mochi_w_cur`: memory probes for the benchmark driver (`getrusage`/`task_info`; `emscripten_get_heap_size`/`mallinfo` in wasm). |
| `main` (benchmark driver) | Reads the store files, times the steps above, writes each answer to a file. Evidence, not shipped. |
| `tools/wasm/uv_stubs.c` | Lean v4.34's runtime (`io.cpp`) calls a few synchronous libuv functions; emscripten has no libuv. These do the same with POSIX calls: `uv_fs_stat`/`lstat` (behind `System.FilePath.pathExists`/`metadata`), `uv_strerror`, and temp-file, link and unlink calls that the read side never makes. |

Also trusted for the wasm build: emscripten (clang, wasm-ld, its libc and
its MEMFS/NODERAWFS file layers), the browser's or node's WebAssembly engine,
and the Lean runtime compiled for wasm32 without threads, GMP, mimalloc or
the asynchronous libuv bindings (`tools/wasm/build-runtime.sh`). The Lean C
for `Init` and `Std` is emitted by the toolchain's own `lean` from v4.34.1's
sources (`tools/wasm/gen-core-c.sh`), the same C the native `libInit.a` and
`libStd.a` are built from.

## Projects (`spec/Mochi/Remote/Projects.lean`, `tools/site/mochid/`; `docs/mochid.md`, "Projects")

Where a request goes is the proved `Projects.route` (`route_default`, `route_project`,
`route_sound`, `route_injective`). Trusted:

| Function | What it does | Logic of its own |
|---|---|---|
| `mochid projects` (`Mochid.lean`) | Reads the registry, `Projects.parse` (`parse_valid`), prints `check`, `list` (with `storeOf`/`mirrorOf`), `caddy` or `route PATH` (splits the path on `/`) | the path split |
| `Projects.caddy` | Renders one `handle /NAME/api/*` (strip `/NAME`, proxy to the port) and one `handle /NAME/dl/*` per project | that Caddy routes as `route` says: checked against `route` on 400 paths by `projects_test.sh` (Caddy also collapses `//`) |
| `remoteToken` (`Main.lean`) | `MOCHI_TOKEN`; else `~/.config/mochi/tokens/NAME` for a project URL (`projectOfUrl`, also of its `/api/...` endpoint); else `~/.config/mochi/token` | none |
| `spawnGet` (`Mochi/Shell/RemoteGet.lean`) | Every GET of the client to a daemon, `mochi mirror` included: starts `curl` and writes `remoteToken` to its standard input as a header, so reads of a private project carry the token | none |
| `install.sh`, `mochid-project`, `mochi-project-env`, `mochi-after-land NAME`, `mochi-github-sync NAME` | Per project: store, token, daemon unit, Caddy routes (validated before Caddy is reloaded, else the old config is kept), forge pages from a snapshot, the GitHub mirror from a snapshot with its own deploy key (keepmodes: a file whose blob is unchanged keeps the parent's exec bit or symlink mode, since Mochi records neither; keepmodes_test.sh). A marker at `/etc/mochid/mirror-hold/NAME` keeps its timer disabled across deploys and makes sync log and exit before export or push; tested by mirror_hold_test.py and mirror_guard_test.sh. | the conventions `/srv/projects/NAME`, `/srv/mirrors/NAME`, `/etc/mochid/tokens/NAME`, and the operator's hold directory (`MOCHI_MIRROR_HOLD_DIR` overrides its default) |

## `mochi upgrade` (`spec/Mochi/Shell/Upgrade.lean`; `docs/mochid.md`, "Client upgrades")

What to install is decided by `Mochi.Remote.Upgrade` (`accept_sound`: the installed
bytes are the published bytes and say the remote's protocol). Trusted:

| Function | What it does | Logic of its own |
|---|---|---|
| `preflight`, `checkRelease`, `authorize` | Run a clean worker in a separate process group before dispatch. Bound its wait with a monotonic watchdog. Require a compatible image and re-exec once. | OS scheduling, time, process groups, path identity, stable protocol floor from the observed pointer |
| `release`, `fetch`, `download`, `unpack` | Fetch the pointer, platform index and a digest-named gzip pack. Verify the compressed digest before decompression and the reconstructed digest before execution. | Canonical TLS origin, SHA-256 tools, local gzip and file I/O. The encoder's page matching only affects compression. |
| `checkedVersionOf` | Probe a hash-checked candidate for protocol and build | OS process status and execution errors |
| `fromSource` | With no runnable published client (or `--from-source`): fetches and hash-checks `vN/src.tar.gz`, unpacks it with `tar`, optionally uses `MOCHI_LAKE_SEED`, otherwise gets the shared cache through Mochi; builds with `nice lake build mochi`, `LEAN_NUM_THREADS=6`; the candidate's hash is its own | that the published source builds a client of its protocol (still checked by `acceptBuild`) |
| `staging`, `install`, `installLocked` | Lock both slots before a payload transfer, reread the installed build, verify the cached or fresh bytes, stage beside the destination and rename only an accepted candidate. | Per-user flock, atomic rename, trusted installation directory |
| `upgrade` | Legacy transport and source builds remain available to explicit callers. Automatic updates use only the indexed pack and report errors. | See `tools/models/update` for the checked protocol and assumptions. |

The human bootstrap `install-client.sh`, published as `dl/install.sh`, discovers
the platform and deployed version, checks the download with `sha256sum` or
`shasum`, probes protocol/build, and renames a staged executable into the chosen
destination (default `~/.local/bin/mochi`). A missing or unexecutable platform
binary uses the hash-checked source and a six-thread native build. This initial
installer is trusted shell I/O, including its version/build comparisons; it
requires no store, root access, Git, or shell-profile edit.

Also trusted: `publish-clients.sh` and `deploy.sh` (`tools/site/mochid/`), which publish
what they built, and the HTTPS server that serves `dl/`.

## `mochi build-cache` (C15a, `spec/Mochi/Shell/BuildCache.lean`; `docs/build-cache.md`)

Which cached files a workspace uses is decided by the proved core (`Mochi.BuildCache.plan`;
`get_sound`, `valid_recorded`). Trusted:

| Function | What it does | Logic of its own |
|---|---|---|
| `walkRel`, `workspace` | Lists the files under the package root (skipping dot-directories) and hashes every `.lean` file and the env files (`lean-toolchain`, `lakefile.lean`/`.toml`, `lake-manifest.json`) with the verified SHA-256; `@platform` is `System.Platform.target` | none |
| `hashFiles` | Hashes files on Lean's task pool | scheduling only |
| `fetchIndex`, `fetchBlobs`, `curlTo` | Read `DIR/index` and `DIR/blobs/HH/H`, or fetch the same paths over HTTP with `curl` (one parallel run for the blobs). The bytes are untrusted: the index is decoded and checked by the core, each blob by `blobOk` | none |
| `get` | Runs `plan`; skips planned files already present with the planned hash; writes each fetched blob that passes `blobOk` to `.lake/build/PATH` (`writeAtomic`: temporary file and rename) | the skip; exit 1 if a blob is missing or corrupt |
| `put` | Runs `lake build` on every module that already has a trace (`+M`) and every module with an object (`+M:o.export`), refuses if it fails or if a source changed meanwhile, hashes `lib/lean` and `ir`, feeds `units` and `putAppend` (core), writes new blobs (rechecking their hash) and appends the new records to `DIR/index` under an `flock` on `DIR/lock`. `--no-build` skips the build | the build-first rule (unproved: that outputs are fresh after a successful `lake build` of those targets); `--no-build` trusts the caller that they are |
| `main` | Parses `get [--dir D \| --url U]` and `put --dir D [--no-build]` | none |

Trusted about Lake and Lean (checked, not proved):

- **Lake's trace hashing.** For a module, Lake accepts (replays) the outputs it
  recorded when the module's source, its in-package imports' outputs, the toolchain
  and the lakefile and manifest are what they were; nothing else it hashes (the
  module name, options, `leanArgs`, package id) varies independently of those files.
  For an object, likewise for the `.c` file, the toolchain, the lakefile's flags and
  the platform. So an entry whose recorded inputs equal the workspace's
  (`valid_recorded`) holds outputs Lake would accept for that workspace. Lake checks
  its own trace again on every build, so a gap here costs a rebuild, not a wrong
  olean, unless the trace and outputs disagree, which only a bad `put` produces.
  Evidence: `tools/build_cache_test.sh`, and the measured fresh workspaces (box and
  MBP) where Lake rebuilt no module after `get`.
- **Olean portability.** Module outputs are the same across platforms (Lake's module
  trace has no platform input; object traces do, and the object step records
  `@platform`). Evidence: Linux-built entries replayed on macOS.
- **The import scanner.** Every import of a Lean file is written `import M` (with
  optional `public`/`meta`/`all`), so `importsOf` (every token after `import`, and the
  next) is a superset of the file's imports. Files read with `include_str` and the like
  are not inputs, as for Lake. Evidence: `tools/build_cache_check.py --traces spec`
  (every in-package import in all 258 traces is found).
- **SHA-256 has no collision** among the files and records involved: equal hashes mean
  equal bytes (for `ws`), and `put_get` assumes no two records share a key with
  different contents (`NoCollision`). Soundness of `get` does not depend on keys.
- **Whoever can write the cache directory is honest**: a record's outputs are what
  Lake built from its inputs. On the box only root writes `/var/www/mochi/build-cache`.

## Multi-Lean (C29, `spec/Mochi/Shell/BuildCache.lean`, `spec/Mochi/Shell/Toolchains.lean`; `docs/multi-lean.md`)

Which entries `get` uses, what `gc` keeps and which toolchains `toolchain gc` removes are
decided by the proved core (`Mochi.BuildCache.Multi`; `MultiProof`: `put_toolchain_sep`,
`get_toolchain`, `get_pins`, `gc_ordered`, `gc_covers`, `gc_budget`, `gc_pinned`,
`gc_evicted`, `gc_lru`, `toolchainGc_inUse`, `toolchainGc_order`, `toolchainGc_budget`,
`pickFor_sound`). Trusted:

| Function | What it does | Logic of its own |
|---|---|---|
| `toolchainOf` | `lean --githash` in the package (elan resolves its `lean-toolchain`); 40 hex digits or none | none |
| `wouldNotDownload` | Refuses to ask `lean` when that would make elan download a toolchain: `lean` on `PATH` is elan's proxy, `ELAN_TOOLCHAIN` unset, and the `owner/repo:version` the file names is not under `$ELAN_HOME/toolchains` | elan's directory naming (`/` → `--`, `:` → `---`); elan overrides (`elan override set`) are not read |
| `pinsOf` | `git rev-parse HEAD` of each directory under `.lake/packages` | none |
| `outPath`, `safeRel` | Map `@pkg/P/X` to `.lake/packages/P/.lake/build/X`, anything else to `.lake/build/X`; refuse absolute paths and `.`/`..` components (an index path that fails is never written) | the path rules |
| `put` (packages) | Adds package steps only if `lake build --no-build` exits 0 (Lake says every default target is up to date); hashes every `lib/lean` and `ir` output of each package | the up-to-date rule |
| `noteUsed`, `readUsed` | Append `KEY MS` lines to `DIR/used` (and toolchain names to `toolchains-used` beside the machine cache); read the latest time per name | none |
| `gcCmd` | Reads index, `used` and blob sizes; pinned = used in the last `--pin-hours` (default 24); runs `gc`; writes the new index and `used` atomically under the cache's `flock`; deletes the blobs that an old entry named and no kept entry names (never a blob no entry names: those are workspace files, `docs/disk.md`) | which blobs are candidates |
| `Toolchains.scan`, `status`, `gcCmd` | List `$ELAN_HOME/toolchains`, their apparent size, last use (log, else the directory's mtime), in use = named by a `lean-toolchain` under the roots (4 levels, skipping `.lake`, `.git`, `.mochi`); remove what `toolchainGc` evicts (`removeDirAll`) | the scan depth and skips |
| `leanfactsFor` | `MOCHI_LEANFACTS` a binary: as before, plus `LEAN_SYSROOT` from the package's `lean --print-prefix` when unset. A directory: lists `DIR/H/leanfacts` and runs `pickFor` on the package's githash; none means the check does not run (said on stderr) | none |

Trusted about Lake, Lean and git (checked, not proved):

- **`lean --githash` names the toolchain.** Two toolchains with the same githash build
  the same outputs from the same inputs (the githash is the commit Lean was built from;
  Lake's own traces hash it too).
- **Package outputs are determined by the toolchain, the platform and the pinned
  revisions.** A dependency package's `.lake/build` (Mathlib's, say) is a function of
  the Lean that built it, `@platform`, and the git revisions checked out for every
  package under `.lake/packages` (its sources and its dependencies' sources). The step
  records all of these, so it is coarser than Lake's per-module traces: any pin change
  invalidates the whole package. Lake re-checks its traces on every build, so a gap
  costs a rebuild. Evidence: `tools/multilean_test.sh` (a fresh copy rebuilds nothing;
  another revision gets nothing).
- **A checked-out package is clean.** `put` hashes no package sources. A package
  directory edited by hand at the same revision would be recorded under that
  revision's pin. Lake never edits `.lake/packages`.
- **Lean refuses `.olean` files from another Lean**, so running the wrong `leanfacts`
  costs a failed check, not a wrong verdict. `pickFor` avoids even that.

## `cove-link`: the C shim (`spec/c/cove_link.c`; D6, `docs/link-protocol.md` §7)

The lead decided D6 (2026-12-09): the C shim is trusted, limited to pty creation, raw termios and Unix sockets, plus reading, writing and closing the descriptors they return. Nothing else is in C. Added under D6's rules for L3's keystroke latency (2026-12-10): the daemons' UDP sockets (`cove_udp_*`, blocking calls in the calling thread, so a datagram costs one system call and no hand-off to an event loop), a write that never blocks (`cove_fd_write_some`), and `poll` with a wake pipe (`cove_poll`, `cove_pipe`), so one thread waits for many channels. Every call is made again on `EINTR`, and every descriptor is close-on-exec except the pty's slave in the child. Every function is exercised by `lake exe linkshim_test` (`spec/LinkShimTest.lean`).

| Function (Lean name) | Contract |
|---|---|
| `cove_pty_spawn` (`ptySpawn`) | A new pty of the given size. The child runs `argv` in `cwd` as a session leader whose controlling terminal is the pty, with the inherited environment (or exactly `env`, if it is not empty). It returns the master and the pid once the child has exec'd; an exec failure is an error, with the child reaped. |
| `cove_pty_resize` (`ptyResize`) | Sets the pty's window size, on the slave (opened by name) if the master refuses, as macOS does. |
| `cove_pty_wait` (`ptyWait`) | `waitpid` of the pty's child: running (only without blocking), or its exit code, or 128 plus the signal that killed it. |
| `cove_fd_read` (`fdRead`) | Up to `n` bytes from a shim descriptor. Empty means end of file; `EIO` on a pty master whose child is gone also counts as end of file. |
| `cove_fd_write` (`fdWrite`) | All the bytes; a partial `write` continues after what it wrote. |
| `cove_fd_close` (`fdClose`) | `close` (not retried on `EINTR`: the descriptor is released). |
| `cove_fd_shutdown` (`fdShutdown`) | `shutdown(SHUT_RDWR)`: a thread blocked reading the socket wakes with end of file, and the descriptor is not released (its reader's owner closes it, so the number cannot be reused under a reader). `ENOTCONN` and `ENOTSOCK` are not errors. Tested in `LinkShimTest.lean`. |
| `cove_term_raw` (`termRaw`) | `cfmakeraw` on the terminal at `fd`; returns the previous `termios`, to restore. |
| `cove_term_restore` (`termRestore`) | Puts back the `termios` that `cove_term_raw` returned (rejects anything else by size). |
| `cove_term_size` (`termSize`) | `TIOCGWINSZ`: rows and columns. |
| `cove_unix_listen` (`unixListen`) | A listening Unix stream socket at `path`, replacing a stale file, with mode 0600 (created under `umask 077`). |
| `cove_unix_accept` (`unixAccept`) | The next connection and its peer's uid (`getpeereid` on macOS, `SO_PEERCRED` on Linux). |
| `cove_unix_connect` (`unixConnect`) | Connects to the Unix socket at `path`, with `SO_NOSIGPIPE` where the OS has it. |
| `cove_udp_bind` (`udpBindRaw`) | A close-on-exec IPv4 UDP socket bound to `ip:port` (host order; port 0: any). |
| `cove_udp_send` (`udpSendRaw`) | One datagram of all of `data` to `ip:port`. |
| `cove_udp_recv` (`udpRecvRaw`) | Blocks for the next datagram: 6 bytes of its sender (IPv4 address, port; big-endian), then at most `n` bytes of it (a longer one is cut). |
| `cove_fd_write_some` (`fdWriteSome`) | As much of `data` from `off` as the socket takes now, never blocking; 0 if it is full (or `off` is at the end). On macOS, where a Unix stream `send` with `MSG_DONTWAIT` still blocks when the data is larger than the room (measured), it sends only when `poll` reports room, and at most the send low-water mark. |
| `cove_pipe` (`pipeRaw`) | A pipe, both ends close-on-exec, as `(read << 32) \| write`. |
| `cove_poll` (`pollRaw`) | `poll` for reading on descriptors given as little-endian `uint32`s, for at most `timeout` ms (`0xFFFFFFFF`: no limit); one byte per descriptor, 1 if it is readable, at end of file or in error. |

Errors are Lean IO errors that carry the `errno` and a name, never NULL: Lean's decoder dereferences the name for some errnos, which crashed the first test run.

## lean-zip (C28, `vendor/lean-zip`, `vendor/lean-zip-common`; `vendor/README.md`)

The vendored DEFLATE/zlib codec. Its round-trip theorem
`Zip.Native.zlib_decompressSingle_compress` and both codec functions rest only on
`propext`, `Classical.choice` and `Quot.sound` (the upstream `bv_decide` proofs are
re-proved in the kernel). What the compiled code trusts beyond the proofs:

| Trusted | Why it is trusted | What it could break |
|---|---|---|
| `@[extern]` byte-array primitives in `lean-zip/c/` (`lean_zip_uget_u32le`/`u64le`, `uset_*` (their copy-on-write step adapted to Lean v4.34.1, `vendor/README.md`), `push_u64le`, `uint32_log2_clz`, `ctz64`, `byte_array_copy_within`, `extend_within`, `presize`, `copy_within_at`, `copy_within_at_u`) | Each computes what its Lean reference body computes (the theorems are about those bodies); upstream checks each against its body in `ZipTest` sweeps | encoding and decoding |
| `@[implemented_by]` in `Zip/Native/Deflate.lean`: `distCodeWord` by `distCodeWordBytesImpl`, `lz77ChainLazyIterPMergedH3`/`NoH3` by their `…Native` loops | Compiled code runs these unproved loops in place of the proved matchers (upstream: differential tests in `ZipTest/PackedTokens.lean`) | **encoding only**: the decoder has no such substitution |
| `lean-zip-common/c/io_ffi.c` (`lean_handle_seek`, `lean_handle_file_size`, `lean_create_symlink`) | File-handle shims; Mochi's history compression does not call them | nothing Mochi uses |

**Consequence for Mochi (to be kept when the cold log is wired in, C28-R1):** a writer must
decompress every segment it compresses, with the proved decoder, and compare the result
with the input before the segment replaces anything. Then the encoder's unproved loops can
only cost compression, never data: a segment is kept only if the decoder gives back
exactly its input. What remains trusted for data is the decoder as compiled, which is the
proved code plus the C primitives in the first row.

## The file mappings (`spec/c/mochi_mmap.c`, C27 S1)

The on-disk index is read in place through read-only mappings
(`Mochi/Disk/Mmap.lean`). A mapping is logically its bytes, `Mmap.model`
(an `opaque` constant, not an axiom). Each accessor is an `@[extern]` definition
whose Lean body is its meaning over those bytes, so every read written with them
is the same read over `model`, and the index reads are proved equal to the spec
over the files' bytes (`IxFmt.changeAtM_eq`, then `ChangeIx.changeAt_eq`). The
shim is trusted to keep this contract:

* `mochi_mmap_open path`: maps the file read-only (`PROT_READ`, `MAP_SHARED`);
  `model` of the result is the file's bytes at open, and the size is fixed then.
  The first 16 bytes (a table's header: magic and count) are copied at open and
  every accessor reads them from that copy (C27-S1-R1): a landing rewrites the
  count in place, and a `MAP_SHARED` mapping would otherwise see the new count
  under its old size. An empty file maps nothing. Errors are `IO` errors naming
  the path.
* `size m` = `model.size`; `u8 m i` = byte `i`, 0 past the end; `u64 m i` = the
  little-endian u64 at `i` when `[i, i+8)` is inside, else 0; `slice m i n` =
  `model.extract i (i+n)` (bounds clamped; the only copy out of a mapping);
  `eqAt m i n b` = whether that slice is `b`, by `memcmp` in place;
  `model m` = a copy of the whole file (tests only).
* A `Nat` offset or length that is not a machine word is treated as past the end
  of any file (`UINT64_MAX`), which is what the bodies say.
* The mapping lives as long as the Lean object; the finalizer unmaps it.
* Assumptions on the files: past the first 16 bytes they are append-only while
  mapped, so those bytes under the size do not change; the first 16 may be
  rewritten, but not while a mapping of the file is being opened (writers and
  `open` run under the store lock). A landing appends at the end of the file,
  never over a torn tail a mapping may already cover. Truncation (recovery
  cutting a torn tail) happens only under the store lock before any mapping of
  that file is opened; truncating a mapped file would make a later read past the
  new end a SIGBUS. No tool replaces a table in place (`cp` onto it truncates
  first); copies and restores write a new file and rename it.

Tests: `mmapcheck` compares every accessor with its Lean body (through
`sliceRef`, proved equal to the body, because Lean's runtime `ByteArray.extract`
panics on offsets that are not machine words) on random, truncated and
bit-flipped files and on the stores' files, and `changeAtM` with the loaded
state for every change of Cove and Mochi; mutating the shim's bounds makes it
fail. `tools/mmap/mmap_asan.sh` builds the shim with AddressSanitizer and
UndefinedBehaviorSanitizer and drives every entry point over the same files,
and over 200 mappings whose file then has its header rewritten and bytes
appended (`live`: every read must still give the bytes at open; the shim before
the header copy fails it).

C27-T-K's current machine-proof gate is `machine/kraken/check.sh`. It checks
the callback, u8's 80-byte prefix, size's 29-byte prefix, u64's 134-byte
prefix and relocated tail jump, and eqAt's 211-byte prefix, relocated memcmp
call, 10-byte suffix and seven-byte header-mismatch block. The gate also checks the helper's 53-byte scalar prefix, allocator CALL and
three header-vector fragments, four scalar header instructions and both
fourteen-byte return blocks, complete SIMD header/setup blobs, the saved-header
copy loop and payload argument/spill/reload blocks. It audits 578 named results using only standard
axioms and cross-checks 248 objdump instruction boundaries/ASTs and every
branch and call target per ELF. It rejects 577
changed branch conditions, changed prefix bytes and displacement fields,
incorrect linked targets, a CALL interpreted as a jump, and incorrect symbol
offsets.

The gate additionally checks the complete finalizer size guard,
stack/map-pointer preparation and reload blocks, its actual munmap CALL and
both free tail targets. The fetched five-instruction guard preserves the full
size and map pointer while selecting the empty/nonempty branch. The three
preparation and two reload instructions preserve the selected caller frame
around the full-width map-pointer spill and restore the original stack.
Complete valid source/spill RAM and disjoint selected code/caller bytes are
supplied resources. The complete release composition is proved below.

`ReleaseRuntime.lean` states the supplied Linux munmap and standard allocator
free boundaries. `MunmapContract` assumes a valid successful finite unmap,
ordinary return-stack RAM, the full encoded return word and System V alignment.
It preserves the selected frame outside the removed range and removes every
represented payload byte from the machine's ordinary RAM map. This models
the revoked mapping access. `FreeContract` assumes valid allocation ownership,
finite execution and the same complete caller ABI, while supplying an explicit
allocator-release predicate for the exact pointer argument. Allocator internal
release metadata and both runtime implementations remain trusted. These are
conditional effects-tree contracts and introduce no axioms. The actual CALL
and tail-jump proofs compose each supplied runtime contract and its caller
frame in two instruction/summary steps.

The unmap availability predicate must also ensure a page-aligned
mapping start and separation of selected caller/code/stack resources from the
complete page-rounded unmap span. Linux removes every page intersecting the
requested span. The theorem observes revocation of the represented file bytes
and the supplied caller frame. [Linux mmap and munmap manual](https://man7.org/linux/man-pages/man2/munmap.2.html).


`finalize_refines` now composes the complete fetched finalizer in fourteen
instruction/summary steps. It frees the original map allocation in both size
branches, retains the exact allocator release effect, revokes every represented
payload byte and preserves the original selected caller-memory/stack/callee-saved
GPR frame. A larger resource frame retains the allocation/heap metadata through
munmap and supplies free availability with the proved resource-frame and revoked
payload facts. The empty branch uses the direct free tail, with its unmap
availability guarded by a nonzero size. Runtime release behavior, valid live
ownership and successful finite availability remain explicit assumptions.

Proved with the pinned Kraken semantics, `foreach_loads` supplies a loaded-
state witness, and `foreach_correct_at`, `size_refines`, `boxed_size` and
`u8_refines_at` prove finite total correctness at arbitrary linked addresses.
The u8 result equals the existing Lean body for every Nat index, using the
saved header and mapped payload in the supplied live-map representation. The
u64 reference assembly equals `rdU64`, each assembled word fits 64 bits, and
the compiled loop produces the exact value. `u64_scalar_refines` proves
complete return for every scalar-valued result. `u64_big_refines` proves the
larger-word path reaches the linked `lean_big_uint64_to_nat` with its exact
unsigned input and original caller frame. Its relocated jump is proved for all
four displacement bytes and checked against the runtime symbol or PLT.

`u64_refines_runtime` proves return of the existing Lean body for every Nat
index and every 64-bit word under `Uint64NatContract`. `runsWith_base` proves
that the runtime-aware executor specialises exactly to the previous engine.
Eight existing machine theorem statements were preserved verbatim. The
128-step bound counts C instructions and a runtime invocation as one summary
step. The runtime's internal execution is covered by the supplied contract.

`NatRuntime.lean` states the supplied runtime ABI. `NatABI.value` denotes the
actual Lean Nat in the result heap, has a unique value, agrees with the scalar
tag below 2^63, and requires live MPZ tag 250 for larger values.
`Uint64NatContract` requires the linked runtime routine to return the exact
unsigned input, preserve selected caller-owned memory and System V callee-
saved registers, and pop the readable return address. Its preconditions
include entry-stack alignment and the caller's allocation-resource predicate.
The actual runtime must satisfy this contract, heap interpretation, allocation
progress and dynamic symbol resolution. These supplied assumptions remain
trusted.

`eq_clamp_refines` proves that eqAt's compiled clamp reaches offset 90 within
32 instructions and selects exactly the existing Lean `Mmap.slice` body for
every Nat offset and length. `eq_mismatch_refines` proves complete false
return when the array length differs from that slice's length, within 40
instructions. `eq_empty_refines` proves complete true return when both are
empty, within 44 instructions. Both equal the existing `Mmap.eqAt` body and
preserve RAM, vector registers and callee-saved registers while restoring the
caller's stack. `ByteArrayABI.lean` supplies the live scalar-array header with
tag 248, a size below 2^64, its eight-byte size field and payload starting at
offset 24. `DecodeD` preserves every earlier decode and listing while adding
byte CMP, SETcc and legal prefixed NOP forms. `eq_suffix_returns` proves the
four instructions after memcmp return the Boolean determined by its low 32
result bits, with the System V caller frame. `ByteReturn` observes the low
eight RAX bits specified for the C uint8_t result and preserves selected
caller-owned memory and callee-saved GPRs. The suffix sets AL and may retain
other RAX bits from memcmp. `eq_false_returns` proves the header-byte mismatch
block returns a full zero and restores the stack. `rel32_call_fetch` proves E8
decoding for every displacement, and the gate checks the target against memcmp
or its PLT entry. `eq_header_iteration` proves each saved-header comparison,
including its mismatch branch, increment and completion test. `eq_header_loop`
composes these instructions into finite execution with an equal-prefix
invariant and exact payload-entry offset. Its bound is at most 147
instructions before a selected continuation. `eq_call_continue` proves the
relocated CALL executes one instruction, pushes the exact eight-byte return
address and reaches its linked entry. The stack slot must already be RAM.
`eqCallData.returnPC` checks the pushed bytes and `eqCallData.memory`
preserves every selected byte outside that slot. `EqExecutor` requires the
shim's own PCs to retain fetched Kraken instruction semantics when a separate
runtime entry uses a summary. Its base instance is the ordinary engine, and
its runtime instance follows from explicit address separation. `eq_begin_loop`
proves the nonempty equal-length guards initialise this loop, and
`eq_payload_prepare` proves its exact memcmp pointers and remaining length.
`eqAt_bytes_iff` relates equal-length byte comparison to the existing Lean
`Mmap.eqAt` body. `eq_header_refines` proves complete equality with the
existing Lean eqAt body for every nonempty clamped comparison contained in the
sixteen saved header bytes. It covers arbitrary Nat offsets and lengths, both
matching and differing bytes, and all header-loop return paths, within 192
instructions. `eq_header_all_refines` includes the length-mismatch and empty
cases under the same saved-header bound. These proofs preserve RAM, ZMM
registers, callee-saved GPRs and the caller's stack frame. Seven earlier
fetched-engine theorem statements remain unchanged and now follow from
runtime-aware versions by `runsWith_base`.

`eq_memcmp_call` composes the actual CALL, the supplied libc summary and the
compiled return suffix in ten instruction/summary steps. `MemcmpContract`
specifies equality of two concrete readable RAM ranges through memcmp's low 32
result bits, finite return, selected caller-owned memory, callee-saved GPRs
and the System V stack frame. Its preconditions include an available-runtime
predicate and entry-stack alignment. The proof checks the pushed return word,
protects the suffix bytes and caller's return address, and excludes the pushed
slot from caller-owned memory. The linked libc implementation must satisfy
this contract and dynamic symbol resolution must reach it. Libc's internal
instruction count remains outside the summary bound. `eq_payload_refines`
composes the payload block with its proved equal prefix. Under the
physical-byte, owned-memory and ABI premises, it returns equality of the
entire selected range in sixteen instruction/summary steps.

`eq_refines_runtime` composes the complete compiled entry point for every Nat
offset and length and every represented ByteArray. It equals the existing Lean
`Mmap.eqAt` body in AL within 200 instruction/summary steps, including all
length-mismatch, empty, header-only and payload-reaching cases. It preserves
selected caller-owned memory, System V callee-saved GPRs and the caller's
return frame. Libc may use caller-saved registers and vector registers.
`EqCallMemory` states the existing RAM slot for the pushed word, its
disjointness from selected memory, runtime availability, entry alignment and
ownership of suffix code and the caller return address. Its source state
accounts for the shim's forty-byte stack reservation. The theorem additionally
requires selected ownership of mapped payload and array bytes, valid live
object layouts, the loaded instruction bytes and linked memcmp target, and
separation of runtime, shim and return PCs. The supplied libc contract and
mapping/environment assumptions remain trusted.

`slice_entry_handoff` and `model_entry_handoff` prove the exported wrappers
reach the linked private slice helper, with exact argument words and unchanged
RAM, ZMM, stack and callee-saved GPRs. Their bounds are twenty and ten
instructions. `slice_entry_spec` proves that the passed offsets select the
existing Lean slice under the callee clamp, for every Nat offset and length.
The gate checks the 55-byte slice and 20-byte model entry prefixes, their
relocated E9 jumps and the private slice target. `DecodeE` adds the emitted A8
byte TEST form while retaining every earlier successful decode and listing.
The complete helper refinements below compose these handoffs with allocation,
initialization, copying and return.

The initial VEX.128 model in `Vector.lean` defines the emitted VMOVQ,
VPUNPCKLQDQ and VMOVDQU store operations over Kraken's existing register and
RAM state. VEX register writes clear the upper destination bits. The
unaligned integer store is proved equal to the pinned VMOVUPS bit-copy store
effects. `VectorDecode.lean` decodes the emitted register/memory fields and
kernel-checks all three instruction samples. Execution assumes CPU and OS
AVX support enabled, including the required extended-register state, and
valid readable/writable RAM for the complete access. Architectural reference
sections are MOVD/MOVQ, PUNPCKLQDQ and MOVDQU in Intel Volume 2B. `VectorFetch.lean` adds bounded incremental VEX fetching and dispatch.
`stepVector_base` proves exact equality to the existing fetchE engine for
other initial opcodes. The three loaded-vector fetch facts are kernel checked,
and the gate compares their actual private-slice ELF bytes and independent
Kraken-parsed operands. Changed vector operands and mnemonics are rejected.
The complete helper results below establish its output-array representation. [Intel instruction reference](https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2b-manual.pdf).

`DecodeF` conservatively adds register PUSH/POP. The private helper's
53-byte saved-register and clamp prefix has seventeen loaded-byte fetch proofs,
and its allocator CALL uses the same generic E8 rule. `Stack.lean` proves the
pinned PUSH effects, eight-byte saved-word round trips and disjoint caller-memory
preservation. The complete helper execution below reuses these facts.

`slice_prepare_correct` instantiates the mixed scalar/SSE/VEX fetched engine
and proves all seventeen prefix instructions reach the allocator CALL with the
existing Lean slice bounds for every Nat argument. The proof accounts for the
four caller-register saves, 56-byte total stack reservation, allocation size
and zero byte-copy counter. Supplied resources give readable/writable save
slots disjoint from selected caller/code/map bytes. The loaded-code versions
of the continuation proofs retain their earlier statements as corollaries.
`NearCall.lean` reuses the existing CALL state through a proved return-address
translation and proves actual E8 execution and saved return-word/frame effects
in the same mixed engine. Allocation and copying remain active obligations.

Both helper epilogues now have seven-instruction mixed-engine return proofs,
`slice_short_returns_concrete` and `slice_payload_returns_concrete`. They return
the complete object pointer, restore all System V callee-saved GPRs and the
caller stack, and preserve the epilogue's entry RAM and vectors. The supplied
`SliceReturnStack` resource gives the four saved words, encoded return PC,
stack relation and untouched r14/r15. Saved register values use explicit
64-bit reconstruction equalities. The POP semantics and a PUSH/POP register
round trip are kernel proved for every general-purpose register, including
RSP. The gate checks both fourteen-byte return blocks in each ELF.

`SliceReturnStack.saved` derives the full saved-word resource from the exact
four-PUSH snapshot, starting with the caller's readable encoded return word.
The argument covers all saved 64-bit register values. `stack_store_other`
proves disjoint stack-word loads survive stores, and `SliceReturnStack.frame`
transports the resource across writes preserving those selected bytes and the
stack/r14/r15 fields. These proofs connect the prologue snapshot to the later
return blocks through concrete saved-word loads and PUSH/POP effects.

The installed Linux client uses legacy MOVQ, PUNPCKLQDQ and MOVUPS header
instructions. This box's GCC defaults to x86-64-v3 and emits VEX forms with the
same production flags. `LegacyVector.lean` defines the legacy register writes
using Kraken's existing upper-bit-preserving update and decodes their fields.
Its MOVUPS store is proved equal to the pinned legacy store semantics.
`LegacyVectorFetch.lean` adds bounded fetch and falls through to the existing
VEX/scalar executor when its decoder rejects. The gate accepts either complete
quoted header sequence and cross-checks each byte and operand against the ELF
and independent assembly parser. Legacy execution assumes CPU/OS SSE2 support
and valid full-width RAM accesses. The VEX sequence retains its explicit AVX
support assumption. The production daemon artifact still requires confirmation.

The vector-header effects now prove that either emitted move/unpack sequence
constructs the same two complete copies of the size word in XMM0. Their
six individual instruction effects include the sixteen-byte output store,
with a supplied valid full-width RAM slot. `header_store_protected` proves
selected disjoint bytes survive that store. `stepMixed_vex` connects a loaded
VEX decode to the mixed engine's instruction effects. The remaining complete
header proof includes its scalar stores and ByteArray metadata interpretation.

The duplicated sixteen-byte store now has proved eight-byte size and
capacity loads, including the unsigned interpretation of every 64-bit word.
`initialized_header_meta` proves the reference stores establish the existing
`ByteArrayMeta` predicate. `initialized_header_layout` also proves reference
count one, one-byte elements and capacity equal to size. The disjoint-range
load lemma accounts for preservation between these stores. These memory
results support the complete compiled header sequence below.

The scalar header instructions have exact loaded-byte fetch and effect
proofs for the count store, returned-pointer copy, tag-value preparation and
tag store. Their four fragments pass the ELF/objdump AST checks in both Linux
artifacts. The sixteen-bit MOV prefix is proved to fall through the legacy
vector decoder to the existing scalar decoder. The signed sixteen-bit store
value is proved to encode the same two bytes as the reference header word.
Composition of these scalar/vector effects into the complete initialiser
remains active work.

The complete seven-instruction header sequences now have loaded-code-scoped
continuation proofs and concrete mixed-engine correctness proofs for both the
32-byte VEX and 31-byte legacy blocks. They establish `ByteArrayMeta`, reference
count one, byte-sized elements and exact capacity, preserve the other GPRs and
flags, and preserve selected bytes disjoint from the fresh 24-byte header.
The byte gate checks both complete blobs and all seven instruction ASTs.

The common eight-instruction saved-header copy iteration has exact read,
write, counter and branch-edge proofs. The bounded loop copies at most sixteen
bytes before its return or payload handoff, with at most 131 instruction steps.
`slice_copy_header_correct` establishes the existing `ByteArrayMemory` for a
nonempty slice contained in the saved header, with at most 128 concrete copy
instructions. Its resources include the already-initialized metadata, valid
source/output slots and disjoint selected code, metadata, source and caller
bytes. The whole slice helper, allocation and memcpy runtime composition,
open/finalization and production mochid artifact confirmation remain pending.
The complete C shim remains listed in this inventory.

`runtimeEngine` supplies one runtime entry around the selected fetched engine.
Its scalar instantiation is proved equal to the existing `withRuntimeUsing`.
`MemcpyContract` explicitly assumes the linked libc routine terminates with the
standard copied bytes, destination result pointer and System V callee-saved
GPR/stack behavior. It requires ABI stack alignment, a complete encoded return
word, valid source/destination RAM, separate source and destination ranges and
separation of the destination from selected protected bytes. The availability
predicate supplies executable runtime code, writable RAM and termination.
`slice_memcpy_continue` composes the actual CALL, this supplied effects summary
and the actual spill reload. `memcpy_array_complete` proves the protected
saved-header prefix and copied suffix establish the existing `ByteArrayMemory`.
The libc implementation and availability assumptions remain trusted.

`AllocContract` explicitly assumes successful `lean_alloc_object` execution,
with ordinary writable heap RAM for the requested raw block, separation from
selected pre-existing bytes and the System V callee-saved GPR/stack return
behavior. Availability includes allocation success, termination, executable
runtime code and valid stack. The return word and ABI alignment are supplied.
`AllocReturn.header_slots` derives all complete header-write slots from that
block. `slice_alloc_continue` composes the actual allocation CALL and supplied
summary. `alloc_call_loaded` supplies this same composition in an engine with
multiple runtime entries. The allocator implementation and its stated
availability assumptions remain trusted.

`ArrayReturn` combines the existing `ByteArrayMemory` with selected caller
memory, the stack return and callee-saved GPRs. Both complete zero-length
post-allocation paths now return the original `m.slice i 0` representation,
including header initialization, the zero-length branch and all POP/RET effects,
in sixteen actual instruction steps. Their premises supply the fresh complete
header slots, separated selected code/stack bytes and saved return resources.

Both complete private-helper zero-length proofs now execute the real save
and clamp prefix, allocation CALL and supplied successful allocator summary,
header initializer, zero-length branch and full return in 35 instruction/summary
steps. The saved-register snapshot yields the caller return resource, the
unchanged allocator CALL slot and the System V alignment. The results retain
the explicit allocator availability/success contract and valid separated code,
map-size and stack resources.

Both exported `mochi_mmap_slice` zero-length refinements now execute through
the normal entry, argument conversion, linked tail jump and complete helper,
returning the original `m.slice i 0` within 55 instruction/summary steps.
They carry the existing live-map representation and zero-Nat argument ABI,
valid separated code/stack/map-size resources and the successful allocator
contract. The original caller's selected memory, stack and callee-saved GPRs
are preserved. New loaded-code-scoped slice/model wrapper continuations use
fetchF while all earlier theorem statements remain intact.

Both nonempty saved-header allocation/copy/return paths now return the exact
existing array representation, reference count one, byte element width and
exact capacity, while restoring the caller frame and selected memory. Their
bound is 23+8 times the byte count, at most 151 instruction/summary steps from
the allocation CALL boundary. Their resources supply the successful allocator,
valid fresh block, original source bytes and the clamped requested array.
`slice_size` and `slice_byte` connect those bytes to the unchanged Lean slice
body.

The complete private-helper and exported-entry refinements now cover every
Nat offset/length whose nonempty clamped slice lies inside the saved header.
They derive the copied bytes from the existing mapped representation and prove
the original Lean slice, full scalar-array header and original caller frame.
Their bounds are at most 168 and 188 instruction/summary steps respectively,
including the actual allocator CALL and supplied successful runtime summary.
Both Linux header encodings are covered. Open and
actual production mochid confirmation remain pending. The whole C shim
remains listed in this inventory.

`AllocAbiContract` supplies the additional successful-allocation ABI
resources needed for the payload path. Its returned object is nonnull and
eight-byte aligned. The later CALL and output-pointer spill slots remain
readable/writable ordinary RAM and are separate from the complete fresh heap
block. Availability, termination and the earlier raw allocation/frame contract
remain supplied runtime assumptions. Its proved projection implies the
unchanged `AllocContract`, and `alloc_abi_call_loaded` composes its complete
effects tree with the actual CALL in a selected execution engine.

The stronger zero/header-copy return theorems expose the complete allocated
pointer and prove preservation of its allocator-owned header word at offsets
four/five. The pinned Lean runtime uses this word for size-class/deallocation
metadata. Its initial correctness belongs to the trusted allocator/runtime ABI.
The C initialization, copying and return preserve its value. The earlier return
theorem statements remain intact as proved corollaries.

The general saved-header prefix-loop proof now permits a selected frame over
untouched output-tail bytes and supplies the strict remaining-length fact at
its payload handoff. Heap-prefix/tail separation, preservation around both
scratch stack words and the real CALL return-word write have proved resource
lemmas. `slice_memcpy_loaded` supports a selected execution engine with several
runtime entries. The earlier loop and memcpy theorem statements are retained
verbatim as corollaries.

The complete private-helper and exported `mochi_mmap_slice` proofs now cover
every Nat offset and length in both Linux instruction encodings, including
empty, saved-header-only and payload-reaching results. They execute the real
argument conversions, tail jump, saves/clamps, allocator CALL, header/setup,
copy loop, memcpy argument/CALL/reload block and full return. The resulting
ByteArray has the exact unchanged Lean slice bytes, reference count one, byte
element width, capacity, aligned nonnull object pointer and original selected
caller-memory/stack/callee-saved-register frame. Bounds are at most 181 and
201 instruction/summary steps respectively. The allocator and libc implementations
remain supplied runtime contracts, each counted as one summary step. Their
successful availability/termination, complete ordinary RAM resources, fresh
heap separation, live CALL/spill words, System V ABI and the initial runtime
private-header metadata remain assumptions. The copied source bytes follow
from the existing stable mapped representation. Open proofs,
runtime ABI instantiation and actual production
mochid confirmation remain pending, and the whole C shim remains listed.

Both complete exported `mochi_mmap_model` refinements now return the exact
existing opaque model ByteArray with its full scalar-array header, aligned
nonnull pointer and original caller frame. They execute the actual ten-step
wrapper and complete private slice helper in at most 191 instruction/summary
steps. `slice_whole` proves the helper's full slice equals the unchanged opaque
model. Scalar-input/offset lemmas account for the helper's raw file-size
argument under the existing size-below-2^63 representation. The same explicit
successful allocator/libc contracts and live mapped-source/RAM/ABI assumptions
apply. The constructor/open obligations remain.


The initializer gate checks all eight compiled instructions, including both
RIP-relative callback addresses, the relocated registration CALL, the global
class-pointer store and the stack/return suffix. ELF symbols and independent
objdump references establish each linked target. The global slot occupies
eight writable data bytes. The loaded-byte fetch proofs cover every signed 32-bit RIP displacement.
They retain the original decoder and all earlier fixed-byte specializations.
The gate snapshots its linked ELF and prints its SHA-256 before running checks.
Wrong targets, register fields and a changed displacement are rejected.
`init_prepare_callbacks` proves the four fetched entry instructions reserve
the stack and pass the exact foreach/finalizer addresses, preserving RAM,
vectors and the other registers. `lea64_all` factors the existing instruction
effects so signed address arithmetic stays explicit in composition. The
registration runtime implementation remains a supplied contract.


`RegisterClassContract` states the successful standard Lean registry boundary.
It returns a nonnull aligned sixteen-byte class whose two callback words equal
the exact entry arguments. The class bytes are separate from the selected
caller resources. Ordinary RAM, successful finite allocation/registration,
class lifetime, the full return word and System V alignment/frame are supplied
runtime assumptions. `ExternalClassMemory.frame` proves preservation through
byte frames. `register_class_call_loaded` composes the actual CALL and the
complete supplied runtime effects in two instruction/summary steps. These
contracts introduce no axioms. Global publication and the complete initializer
are proved below.


`init_prepare_relocated` proves the four fetched preparation instructions
with arbitrary linked callback displacements. The earlier fixed-byte
preparation statement follows as a corollary. `init_store_loaded` proves the
actual RIP-relative global store writes every class-pointer bit and preserves
selected disjoint RAM. `load_stored_u64` proves exact unsigned reconstruction
for every 64-bit word. `init_return_loaded` proves the real stack restoration
and RET preserve the full class pointer and original caller frame through
every saved return-address bit. The complete initializer proof below composes these blocks.


`init_publish_loaded` composes the actual global store, stack restoration
and RET in three instruction steps. It preserves the registered class bytes,
publishes the exact complete class pointer and restores the selected caller
frame. The class, continuation code and saved return word have explicit
ownership and separation from the global slot. The complete initializer proof below includes entry and registration.


`init_refines_runtime` proves the complete fetched initializer in nine
instruction/summary steps. It reserves the call stack, passes both exact
linked callback pointers, executes the registration CALL and supplied runtime
effects, publishes the complete returned class pointer, restores the stack
and returns through every saved return-address bit. The selected original
caller memory and callee-saved GPRs are preserved. The resulting live class
contains the finalizer and foreach pointers in their pinned ABI fields.
The registered class is disjoint from the selected caller and global-slot
resources. Successful finite registration/allocation, the runtime heap/ABI
interpretation, ordinary separated RAM and the standard runtime implementation
remain explicit assumptions. Constructor/open and actual production mochid
confirmation remain pending.

The Linux constructor's two FS-relative canary instructions use the
conservative `decodeG` extension in `Canary.lean`. Every successful existing
scalar decode is preserved. The added forms translate to the pinned scalar
load and subtraction effects at the 64-bit linear address `fsBase + 0x28`.
The actual FS base is a stable thread-local parameter. Its agreement with the
CPU, the live ordinary TLS word and preservation of that word across runtime
calls remain hardware and OS ABI assumptions. Loaded-byte fetch and exact
load/subtraction effects are kernel-checked. Equality with the saved canary
sets ZF and clears the subtraction result. The byte gate locates both quoted
instructions within the constructor and checks their complete instruction
boundaries, segment, operand address and registers against objdump.

`open_epilogue_loaded` proves all nine normal-return instructions in both
emitted Linux frame layouts. They load the saved canary, execute its TLS
subtraction and conditional branch, restore the complete stack and four saved
registers and return the unchanged full IO result pointer through the complete
saved return word. `OpenReturnStack` states the live original caller words.
The saved and live canary words must agree. The complete thirty-seven-byte
suffix and every instruction AST are cross-checked against each ELF. The
constructor body and its error paths still require composition with this
return theorem and the Linux/runtime contracts.

`open_prologue_loaded` proves all eleven fetched constructor entry instructions
before `pthread_once`, for both frame sizes and arbitrary signed 32-bit linked
displacements. The four actual saves provide `OpenReturnStack`. Selected
caller RAM, code and TLS bytes survive the writes under the explicit frame
separation conditions. The entry copies the live canary to its actual stack
slot, retains the path in RBP and passes the exact linked `map_init` and
`map_once` pointers. The complete fifty-one-byte entry is cross-checked with
its two independently verified RIP targets. The once-control symbol occupies
four aligned writable bytes with an initial zero ELF image. The entry and
return gates require the same frame size. The library call, constructor body,
error paths and final whole-function composition remain pending.

The constructor composition uses explicit external state alongside the CPU.
`World.lean` preserves the original CPU effect trees on supported instructions
and delegates external boundaries to a supplied world transition.
`runsWith_optional_world` proves that each finite CPU block retains that
external state in Kraken's `Eventually` semantics. `open_prologue_boundary`
reaches the actual `pthread_once` CALL while retaining the original caller
return address and the saved caller and canary resources.

`LinuxOpen.lean` models the response of each completed Linux libc `open` call.
Descriptors fit nonnegative signed 32-bit integers. Failure returns low EAX
bits equal to minus one and supplies positive errno. EINTR is exactly errno
four. The stream includes permanent interruption. Completion composition
requires a finite interruption prefix and separately proved fetched iterations.
The stream's agreement with actual OS responses and finite libc execution
remain environmental assumptions. `LinuxOpenAbi.lean` states those supplied
runtime effects, valid C path and ordinary errno/stack resources, exact
read-only/CLOEXEC flags, System V call alignment and selected caller frame.
Its result contract constrains the low 32 RAX bits. Caller-saved upper bits
may vary. Failure makes the ordinary four-byte errno word readable with the
returned number. `open_result_loaded` proves the actual three-instruction
MOV/TEST/JNS sequence classifies that value and preserves the complete RAX
word, RAM and vectors for both emitted layouts. `open_errno_loaded` proves
the actual ordinary errno load, comparison and near branch, with exact
zero-extension into RDI and preservation of the other registers, RAM and
vectors. Exactly errno four reaches its retry continuation. The generic
near-JNE fetch proof rejects every incomplete instruction prefix through the
unchanged decoder. The rest of the constructor,
all iteration obligations and the final loads/safety/completion statement
remain open. These contracts add no axioms. `ErrnoLocation.lean` states the finite
standard libc errno-pointer query, with exact full RAX pointer, selected
System V caller frame and ambient live thread/stack RAM. Its availability
predicate is supplied at the standard-runtime boundary.
`open_errno_path_loaded` composes the actual CALL, complete locator effects
and all three fetched decision instructions in five steps. It retains exact
errno in RDI, the thread-local pointer, selected original caller RAM and saved
registers, and distinguishes the retry checkpoint from the error branch.
The ambient availability predicate must depend on the preserved RAM and SP.
The complete constructor and loop invariants remain pending.

`ElfInput.lean` quotes the complete captured ELF bytes. The balanced
input's stored-byte and bounded-read proofs exclude traversal fallback
for admitted file positions. Numeral leaves retain the original byte-array
interpretation through a kernel-checked equality for every index. `ElfSymbol.lean` checks the ELF64 x86-64
header, bounded symbol/string/section tables, sized function placement
and executable file-backed PT_LOAD correspondence. Python supplies search
indexes whose facts are checked in closed Lean certificates. The raw-byte
quotation and external capture/cross-check remain part of the build-input
interpretation. MIT attribution and source hashes record the adapted
buzzsaw infrastructure. `ElfText.lean` constructs a finite code-memory
witness and derives loaded symbol prefixes from the current text image.
`ElfAccessor.lean` connects the actual relocated u8 and size entries with
their existing Lean bodies, including every natural u8 index. `Safety.lean`
derives admitted effects for every execution prefix and an inhabited final
state from each finite total-correctness proof. The supplied premises include the
current text relation, map/model representation, Nat ABI and caller return.
Native executable permissions, relocation and runtime symbol binding
remain explicit hardware/loader assumptions. The gate checks sixty-two
closed certificate/refinement reports per image with standard axioms,
including finite code-memory witnesses, explicit safety/completion and
rejection of incorrect symbol/load indexes and file offsets.
Whole constructor loads, safety, completion and opaque open/model FFI
interpretation remain pending. The shim stays in the TCB.

`ElfGlobals.lean` checks both sized initial globals against the whole ELF,
including their BSS section and writable PT_LOAD zero-fill bounds. Its
loading witness contains the current text, zero `map_once` word and zero
`map_class` word in one finite memory. Modular relocation preserves their
separation. Closed certificates reject incorrect global symbol/load indexes
and addresses. The loader interpretation includes ordinary PT_LOAD
zero-filling. Caller stack, TLS and heap loading remain supplied.

`PrefixSafety.lean` proves a generic world-transition safety predicate equal
to the existing CPU safety predicate. `OpenSafety.lean` derives admitted
effects for every finite prefix of the concrete open retry loop over every
response stream, including infinite EINTR. The explicit response cursor
ensures a retry block takes a step before it restores the invariant. These
results use the existing runtime contracts and availability premises.
Completion retains the existing finite-interruption assumption.

`InitInputs.lean` packages the existing initializer's physical caller and
registration-runtime premises. `InitBytes.lean` derives its earlier code
fragments from one complete thirty-nine-byte window and executes the
nine-step callback with external state preserved. `ElfInit.lean` obtains
the window from the checked ELF placement and current text image. Closed
artifact certificates check its exact callback, registration and global
publication displacements, complete return, every-prefix safety and final
state witness. `OnceCallback.lean` composes the actual constructor CALL and
compiled callback between supplied native pthread_once dispatch and
resumption. Native control-word/ABI behavior, finite dispatch/resumption,
callback stack/code resources and registration availability remain explicit
runtime premises. Whole constructor entry composition and the opaque
open/model FFI interpretation remain pending. The shim stays in the TCB.

`OpenLoopBytes.lean` retains the entire forty-three- or forty-four-byte open loop
window and derives every fetched fragment and owned continuation.
`OpenRetryContext.lean` composes the actual argument moves, open CALL,
result classification, errno locator/decision and valid-string retry
branch over every finite EINTR prefix. Its final state has the exact
response index, descriptor/error bits, ordinary errno and original caller
frame. Each finite prefix of permanent interruption also reaches its next
loaded argument boundary. Completion assumes a finite interruption prefix.
The context collects the existing finite libc/locator contracts, selected
response-stream availability, valid borrowed string, hardware/code effects,
ordinary separate call slots and live selected caller resources. It adds
no runtime contract or axiom. The gate checks the entire contiguous window
with both linked CALL targets, objdump instruction operands/boundaries and
branch targets, and rejects every changed byte and alternate condition.
Whole-entry constructor composition and the opaque open/model FFI
interpretation remain pending. The shim stays in the TCB.

`OpenTerminal.lean` connects the concrete finite retry loop to its exact
fstat-preparation entry or terminal-error path. The error outcome executes
the actual errno locator CALL and decision and retains the exact positive
number, response index and original caller frame. `ErrorDecodeCall.lean`
connects the common decoder CALL/publication and all three failure routes
with the supplied error-value representation and saved path. The ENOMEM
route uses actual twelve. `ErrorLocateClose.lean` composes errno lookup,
capture and descriptor close in six steps and preserves the original
zero-extended number through close. `HeartbeatIOFinish.lean` composes the
actual heartbeat CALL with complete error/success IO allocation and normal
return in nineteen/twenty steps. Success retains the saved-header mapping.
All subsequent code, TLS and saved-stack loads follow from retained frames.
These introduce no runtime contract or axiom. Existing finite runtime
availability, ordinary separated call slots and logical error-value FFI
interpretation remain supplied. The gate retains the same checked byte
windows and audits all new statements. Whole-entry constructor composition,
dynamic selected heap resources and the opaque open/model FFI connection
remain pending. The shim stays in the TCB.

`ExternalAllocInputs.lean` retains the existing physical allocation and
wrapping premises. `ClassIOSuccess.lean` composes the exact linked class
load with both heartbeats, external wrapping, IO allocation and original
caller return in thirty-four VEX or thirty-six legacy C/runtime steps.
The legacy path grows selected ownership after the actual class spill and
protects that word across both runtime calls. `CloseIOSuccess.lean` adds
the actual descriptor argument move, CALL and supplied libc effects for
thirty-seven or thirty-nine steps. `IOFrame.lean` transports the original
selected caller memory through these stages. The complete result retains
the physical IO object, nonnull external payload, exact external header/class,
saved-header mapping and native mapping pointer. Existing finite runtime
availability and caller/code/resource premises remain explicit. Whole-entry
constructor composition and opaque FFI interpretation remain pending.
The shim stays in the TCB.

`HeaderIOSuccess.lean` composes every positive saved-header count from one
through sixteen with the complete close/allocation return in fifty-eight
VEX or sixty legacy C/runtime steps. `MapHeaderIOSuccess.lean` adds the
actual pointer store and min(size, sixteen) preparation for sixty-two or
sixty-four steps. Ownership grows after the native pointer and saved-header
stores, then projects the original caller frame. `MmapWorld.lean` executes
all six ABI argument moves, the mmap CALL, supplied Linux effects and both
actual result branches over the external world. Its outcome retains the
exact file bytes or positive errno, all returned registers and the selected
caller resources. The native entry is required to differ from the C return
PC. Existing libc availability and byte-model contracts remain supplied.
`PrefixSafety.lean` also composes safety through proved intermediate
boundaries and derives all prefixes from finite world completion.
Whole constructor entry/branch composition and opaque FFI interpretation
remain pending.
The shim stays in the TCB.

`ErrorIOInputs.lean` packages the existing nineteen-step error heartbeat,
allocator and caller-return premises. `ErrorFootprint.lean` instantiates the
existing decoder contract with a live error graph, its representation frame
proof and separation from the next C return word. Checked projections entail
the original error interpretation and decoder contract. The native ABI must
supply that footprint and frame proof. The selected memory set grows to
protect the graph through the existing heartbeat/allocator contracts.
`DecodeErrorIO.lean` executes the actual decoder CALL/publication and complete
error return in twenty-two C/runtime steps. `ErrorIORoutes.lean` adds the
actual open route for twenty-four steps and the saved-errno or ENOMEM routes
for twenty-five, with ENOMEM exactly twelve. The result retains the logical
error, complete IO error object and original selected caller frame. Native
representation/resource instantiation and whole-entry composition remain
pending.
The shim stays in the TCB.

`ErrorCleanupIO.lean` composes saved-errno argument preparation, native free,
descriptor close and errno capture through represented IO error returns.
`MmapPhase.lean` composes both actual mmap outcomes through original caller
return for both compiler layouts, preserving the exact file-byte or logical
error interpretation and selected caller memory. `MapInitWorld.lean` adds
the actual size load, NULL pointer store, size store and empty-file decision.
Empty files execute the complete close and success return. Positive files
continue through both mmap outcomes. Every native continuation supplies
physical code, ABI and resource inputs to previously checked C execution
proofs. Native resource realization, remaining constructor entry/fstat/malloc
composition and opaque FFI interpretation remain pending.
The shim stays in the TCB.

`MallocPhase.lean` proves the actual allocation argument, CALL, pointer save
and null decision, followed by either exact ENOMEM cleanup or the complete
initialized-map continuation. `FstatWorld.lean`, `FstatPhase.lean` and
`FstatPrepared.lean` compose the actual descriptor/stat-buffer moves, CALL,
size/error result decision and both complete return paths. `OpenPhase.lean`
adds every finite EINTR prefix and both terminal outcomes. Its descriptor
continuation retains both the saved descriptor and its ABI-significant low
AX bits. `OpenInitialPhase.lean` adds the first string-tag check and C-string
pointer preparation. Together these results cover the actual code after
pthread_once through the original represented IO return in both layouts.
Native code/resource factories, entry/once integration and the logical FFI
interpretation remain supplied or pending. The shim stays in the TCB.

`OnceNative.lean` restricts each supplied native dispatch/resumption step
to an address outside the supplied shim predicate. Its warm path returns a
represented registered class. Its cold path executes the complete checked
initializer before native resumption. The actual constructor CALL executes
in either case. `OpenPrologueInputs.lean` supplies the eleven fetched entry
instructions from physical stack, TLS and code resources. `Constructor.lean`
composes the complete entry, both once paths, every finite EINTR prefix and
all later C branches through the original represented IO return for both
layouts. These are conditional machine theorems. Actual full-ELF native
address-predicate and code/resource factory instantiation, logical runtime
representation and the opaque FFI interpretation remain pending. Native
pthread/libc effects, allocation progress and stable mapped bytes stay supplied.
`OpenPhase.lean` and `OpenInitialPhase.lean` additionally prove every finite
post-once execution prefix safe for every stream, including infinite EINTR.
The shim stays in the TCB.

`Constructor.lean` also proves whole-entry safety for every finite prefix
and every response stream, including infinite EINTR. A shared checked entry
lemma supplies the actual post-once state to completion and safety.
`WorldWitness.lean` derives an inhabited final state when every supplied
external action admits a successor for an established postcondition. This
property follows directly for the existing Linux open dispatcher from the
pinned effects semantics. The constructor witness retains the exact IO
mapping/error interpretation, original caller frame and consumed-response
index. Generic external dispatchers must separately supply the same
inhabitation property. The full-ELF address/resource realization and opaque
FFI connection remain pending. The shim stays in the TCB.

`ElfShimScope.lean` defines an ELF-backed exclusion predicate covering all
bytes of the eleven named shim functions, using the existing independent
full-ELF symbol checker. Both complete-ELF certificates prove every relocated sized
symbol span belongs to that predicate. `ElfPrologue.lean` derives all fifty-one
entry bytes from the loaded complete ELF. Its resources contain stack, TLS,
ownership and engine premises. The actual bytes and linked initializer/control
targets are checked separately. Entry completion and prefix safety follow.
`ConstructorDispatch.lean` proves that the complete mixed SIMD engine retains
ordinary scalar, branch, ENDBR64, scalar word-store and near-CALL effects.
The gate audits at least 149 artifact reports per image. Whole-constructor
physical factory and native ABI realization and the opaque FFI connection
remain pending. The shim stays in the TCB.

`ConstructorCpu.lean` binds the existing fetched engine, native effects and
external dispatcher. Its code equations derive from checked ELF C spans and
native selectors outside those spans. `MmapResources.lean` derives every
mmap C-step equation from that fixed instruction model. `ElfFragment.lean`
loads bounded internal instruction windows from each checked full-ELF symbol.
`ElfMmap.lean` derives all mmap argument/CALL/result bytes, linked target and
C-step equations from the complete ELF. It also derives native-entry/return
separation from the selector bindings. The supplied physical resources contain
native ABI contracts, available RAM/ownership/alignment and the descriptor's
byte model. They contain no C-byte, C-target or C-step equation premise.
Whole-constructor factory and runtime representation realization and the
opaque FFI connection remain pending. The shim stays in the TCB.

`ShimCpu.lean` binds the existing partial scalar decoder to the checked
thirty-nine-byte initializer window and the mixed scalar/SIMD decoder to
constructor code. `DecoderRanges.lean` proves the initializer selection and
relocation-preserving separation of the two code ranges. Both full-ELF
certificates check the concrete range ordering and bounds.
`InitResources.lean` derives the old initializer code equations from this
fixed dispatcher and the checked ELF scope. Its resources retain the native
class-registration contract, caller stack and class-slot RAM, ownership,
alignment and allocation availability. The new loaded initializer completion,
safety and final-state witness use these physical resources with every C byte,
linked target and C-step equation derived by the checker. Existing theorem
statements and spec definitions are preserved. The gate audits seventy-seven
artifact reports per complete image, including the fetched mmap argument,
CALL and both result branches. Whole-constructor factory realization, native
ABI/runtime representation and the opaque FFI interpretation remain pending.
The shim stays in the TCB.

`PrologueEngine.lean` and `PrologueResources.lean` derive all eleven
constructor-entry instruction equations from the fixed scalar/mixed CPU and
loaded complete ELF. Their physical resources contain stack/TLS and ownership
premises. The old C-byte, C-target and C-step fields are derived separately.
`MmapShim.lean` executes the mmap argument/CALL/result block in that same CPU.
`OnceResources.lean` derives the actual once CALL and initializer callback
bytes and instructions from both checked ELF symbols. Native dispatch and
resumption start outside all eleven checked C spans. The cold callback executes
the compiled initializer and stores the represented class. The warm outcome
retains the registered class. The supplied native once contract, registration
ABI, physical callback resources, code preservation and finite native
availability remain assumptions. Both complete images have checked completion,
every-prefix safety and final-state witnesses for the entry, mmap and once
blocks. Once's witness requires inhabited external actions. The gate audits
at least 149 artifact reports per image. Remaining constructor resource
factories, native ABI/runtime representation and opaque FFI interpretation
remain pending. The shim stays in the TCB.

`ElfConstructorEntry.lean` composes the actual prologue and both native
once outcomes in the fixed fetched CPU. Full-text preservation after the entry
stores follows from selected code ownership. The checked prefix reaches the
post-once boundary at entry+56, retaining the original saved caller, the
registered class and the external world. Both complete ELF images carry
completion, every-prefix safety and an inhabited final-state witness. The
native once and registration ABI, physical callback resources, protected RAM
and finite native availability remain explicit. Later constructor resource
factories and the opaque FFI interpretation remain pending. The shim stays in
the TCB.

`OpenEngine.lean`, `ElfOpenRetry.lean` and `ElfOpenInitial.lean` derive the
post-once string-tag preparation and complete Linux open/EINTR loop from the
same fetched CPU and checked whole-ELF windows. Physical open/errno resources
supply native ABI contracts, live readable memory, protected code and path
bytes, stack alignment and finite native availability. The builders derive
C bytes, call targets, every C-step equation and call/query separation.
The dispatcher uses the existing Linux response-stream model. Every finite
EINTR prefix reaches its precise terminal descriptor/error result with the
consumed-response index and original selected frame. Every finite execution
prefix remains safe for arbitrary streams, including infinite EINTR.
The existing external-effects semantics supplies an actual final-state witness
for responsive completion. The first-attempt preparation also has an inhabited
CPU-state witness. The gate requires at least 149 artifact reports per complete image.
Later constructor resource factories and the opaque FFI interpretation remain
pending. The shim stays in the TCB.

`ElfFstat.lean` derives the descriptor/stat-buffer preparation, native fstat
CALL and result test from the same loaded whole ELF and fixed fetched CPU.
Its native resources retain the writable stat buffer, signed descriptor,
errno address, aligned call stack, selected memory frame and finite native
fstat contract. The generated image certificates check the preparation and
CALL/result bytes, linked target and C-span separation. Both native outcomes
reach their exact size/error branch with every-prefix safety and an inhabited
final-state witness. Later error/return resource factories and the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`ElfMalloc.lean` derives the thirty-two-byte allocation argument, actual CALL,
full pointer save, null test and both successor branches. Its physical inputs
retain the native allocation contract, availability, call-slot memory, stack
alignment and protected result instructions. `ElfMapInit.lean` derives all five
instructions that load st_size, initialize the two map words and select the
empty/nonempty path. Its physical resources retain readable stat storage,
writable map words and the selected code/memory separation. Both checked ELF
images carry completion, every-prefix safety and final-state witnesses for
these blocks. Their original specifications and theorem statements are
preserved. Full constructor composition, later error/return factories and the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`IOEngine.lean` and `IOResources.lean` derive every compiled instruction in the
successful IO-return suffix from the complete ELF. The native allocation and
heartbeat contracts, wrapped-object representation, saved caller stack, TLS
canary, live memory, code ownership and finite availability form the physical
premises. The builder derives the argument, CALL, guard, full result-header and
payload stores, jump, canary check and caller return. It also derives all C-step
equations, linked native targets and C/native separation. Each image has a
checked twenty-step completion to the represented IO object and original caller,
every-prefix safety and an inhabited final-state witness. Whole-constructor
resource composition, later error factories and the opaque FFI interpretation
remain pending. The shim stays in the TCB.

`ExternalEngine.lean` and `ExternalResources.lean` derive the emitted VEX
external-object allocation and wrapping prefix and compose it with the fetched
IO-return factory. The physical continuation supplies native IO resources for
each represented wrapped object. Full-text preservation follows from its
selected caller-memory frame and text ownership. Every C argument, CALL,
guard, header/class/map store, packed vector operation and later IO instruction
comes from the checked ELF. Native bindings and availability, class/mapping
representation, selected ownership, saved stack and TLS remain explicit.
The current Linux images require 161 artifact reports, including thirty-one-step
completion from external allocation through the represented caller return,
every-prefix safety and a final-state witness. The 149-report legacy-layout
checks remain available while its external wrapping factory is pending.
Whole-constructor resource composition, later error factories and the opaque
FFI interpretation remain pending. The shim stays in the TCB.

`HeartbeatVexResources.lean`, `ClassVexResources.lean` and
`CloseVexResources.lean` realize the remaining successful close/class/heartbeat
prefix in the same fetched CPU. The scalar class load is checked against the
initializer's registered class slot. Native close preserves that word and the
full loaded text through selected ownership. Physical heartbeat and allocation
continuations feed the fetched external-object and IO-return builders. The
current Linux images require 181 artifact reports, including thirty-seven-step
completion from descriptor preparation through the represented IO object and
original caller return, every-prefix safety and a final-state witness. Native
ABI/bindings, live mapping/class memory, caller stack/TLS and ownership remain
explicit. Whole-constructor resource composition, error factories and the opaque
FFI interpretation remain pending. The shim stays in the TCB.

`ErrorIOResources.lean` fetches the error heartbeat, allocation, result header,
canary and caller return. `ErrorFootprintResources.lean` selects one actual live
error footprint and retains its representation across those stores. It proves
the existing `ErrorWithFootprint` interpretation for that witness. The older
universal-footprint continuation includes footprints that leave no room for a
fresh nonempty allocation. The fetched physical wrapper carries a selected
footprint with sufficient allocator resources and proves the original result
predicate. Existing definitions and theorem statements are preserved.

`DecodeErrorResources.lean` composes the actual decoder CALL, native return,
error-pointer publication and error IO suffix in twenty-two modeled steps.
`ErrorRouteResources.lean` fetches the open-error, mmap-error and ENOMEM argument
moves and backward jumps. Current Linux images require 229 artifact reports,
including twenty-four-step open-error and twenty-five-step mmap/ENOMEM returns,
every-prefix safety and final-state witnesses. These instances use the selected
physical footprint and derive every C instruction equation from the complete
ELF. Native decoder/allocation/heartbeat ABI and bindings, selected memory and
stack/TLS, finite availability and represented-error frame stability are explicit.
Whole-constructor resource composition and the opaque FFI interpretation remain
pending. The shim stays in the TCB.

`CleanupCallResources.lean`, `LocateCloseResources.lean` and
`PreparedErrorResources.lean` derive native close/free argument preparation,
errno location/capture and decoder argument moves from the complete ELF.
The physical cleanup records select the later decoder footprint. Their actual
image instances execute descriptor closure and the ENOMEM return in twenty-eight
modeled steps, fstat-error cleanup in thirty, and mmap-error query/close/free
cleanup in thirty-four. Map release and its saved errno are also checked in a
twenty-eight-step suffix. Each path preserves the original represented-error IO
postcondition, caller frame and external world, with every-prefix safety and a
final-state witness. Current Linux images require 272 artifact reports.

Native close/free/errno/decoder/heartbeat/allocation ABI and bindings, live
availability, selected memory/stack/TLS and error-representation frame stability
remain explicit. Whole-constructor resource composition and the opaque FFI
interpretation remain pending. The existing tiny-header proof uses the added
`fetchH` word zero-extension decoder. Joining that header window to the mixed
fetched CPU is a remaining composition obligation. The shim stays in the TCB.

`HeaderCpu.lean` composes the existing ordinary and word-extension scalar
decoders at the checked header windows, retaining the previous fetched shim
CPU elsewhere. `HeaderSelectors.lean` proves the ordinary/tiny windows disjoint.
`HeaderCopyResources.lean` derives the original bounded header-copy inputs from
complete ELF slices and nine physical RAM/ownership resources. The current image
instances execute every positive header count from one through sixteen and reach
descriptor close in at most twenty-one modeled steps, preserving the exact copied
bytes and original `HeaderCopyResult` frame. Completion, every-prefix safety and
final-state witnesses run in that fixed composed CPU. Current Linux images require
296 artifact reports. The generic adapter reuses the existing copy statement and
keeps the emitted C instructions as fetched operations.

`HeaderCloseWindow.lean` proves that the existing successful close/IO suffix
keeps its original fetched CPU effects. `IOTarget.lean` and
`IOHeaderResources.lean` transport the previously realized physical IO suffix into
the composed CPU. Linked native allocation and heartbeat entries are proved
disjoint from every header window under relocation. Its twenty-step represented
IO-object return has completion, every-prefix safety and a final-state witness
in that CPU.

Joining the remaining nonheader native/resource builders into this composed CPU,
completing the whole physical constructor and connecting the opaque FFI
interpretation remain pending. Native ABI and physical resource assumptions remain explicit. The shim
stays in the TCB.

`HeaderScope.lean` proves that every selected header point lies in the checked
ELF constructor symbol. Excluding native overrides on C therefore preserves
every native action in the composed CPU. The suffix adapters retain the existing
external-object, heartbeat, class and close inputs, with their original successful
postconditions. `HeaderVexResources.lean` and `HeaderPrepareResources.lean` carry
physical pointer/header storage and native continuations. Their image instances
fetch the pointer store and bounded count, execute every positive header count
from one through sixteen, and continue through descriptor close, class load,
heartbeats, allocations, result stores, canary and original caller return. The
original represented mapping/IO result holds in at most sixty-two modeled steps,
with every-prefix safety and a final-state witness in the same composed CPU.
Current Linux images require 312 artifact reports.

Native ABI and finite availability, selected RAM and protected text, caller
stack/TLS and physical pointer/header resources remain explicit. Joining the
remaining constructor prefix and error paths into this CPU and connecting the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`HeaderPrefixCpu.lean` derives unchanged constructor-prefix effects and preserves
selected external actions in the composed header CPU. `MmapHeaderInputs.lean`
and `MmapDispatchInputs.lean` derive both actual mmap outcomes from physical
resources in that CPU. The error adapters preserve allocation and heartbeat
bindings, original caller stack/TLS and the complete error IO return. The chosen
error footprint survives decoder publication and the original twenty-two-step
represented-error return. All three image-level paths have every-prefix safety
and final-state witnesses. Current Linux images require 340 artifact reports.

The normal gate checks the exact-flags shared shim and the recorded local795
daemon. Native ABI, finite availability, selected RAM/protected text, caller
stack/TLS and representation stability remain explicit. Whole-constructor
resource composition and the opaque FFI interpretation remain pending. A deployed
binary has not been captured. The shim stays in the TCB.

`HeaderOffsetCpu.lean`, `CleanupHeaderResources.lean` and `ErrorRouteHeader.lean`
derive unchanged effects for every emitted error route, descriptor close, errno
query/capture and map release in the composed CPU. Their ELF instances retain
the original represented-error postconditions in twenty-four through thirty-four
modeled steps. `MmapPhaseReturns.lean` joins physical continuations with mmap
classification. Its image-level instance derives the success and failure code
from the complete ELF and proves the original mapping-or-represented-error phase
result, every-prefix safety and final-state witnesses. The native binding bundles
contain ABI/address facts for the physical resources. Current Linux images require
365 artifact reports.

The code/ABI boundary retains the explicit native contracts, finite availability,
selected RAM/protected text, caller stack/TLS and error-footprint stability.
Whole-constructor prefix composition and the opaque FFI interpretation remain
pending. Tests cover the exact-flags shared shim and recorded local 795 daemon.
A deployed binary has not been captured. The shim stays in the TCB.

`PrefixInputs.lean` preserves the original physical fstat, malloc and map-storage
input records across the composed CPU. Their ELF factories derive the unchanged
prefix and native-entry effects. `MapInitReturns.lean` joins the actual size load,
zero pointer store, size store and branch to physical empty-file close or the
complete mmap phase. The image theorem proves the original initialized-map
result for both file sizes, every-prefix safety and final-state witnesses.
Current Linux images require 387 artifact reports.

The physical continuation carriers contain native ABI/binding facts and selected
storage resources. They use the existing Effects universe. Native contracts,
finite availability, selected RAM/protected text, caller stack/TLS and error
footprint stability remain explicit. Allocation/fstat/open/once composition and
the opaque FFI interpretation remain pending. Images cover the exact-flags shared
shim and recorded local 795 daemon, with no deployed capture. The shim stays in
the TCB.

`AllocationStatReturns.lean` joins native malloc and fstat outcomes with physical
continuations. The actual ELF instances execute the null-allocation ENOMEM close
path, successful allocation/storage initialization, fstat-error cleanup and the
successful mapping path. Both phases retain the original represented mapping or
error result, caller memory and external world, with every-prefix safety and
final-state witnesses. Current Linux images require 401 artifact reports.

Continuation carriers hold physical storage resources and native ABI/address
facts. Native contracts and finite availability, selected RAM/protected text,
caller stack/TLS and error-footprint stability remain explicit. Argument setup,
open/once/entry composition and the opaque FFI interpretation remain pending.
Only the exact-flags shared shim and recorded local 795 daemon are captured.
The shim stays in the TCB.

`StatPrepareRetarget.lean` transports the original two argument moves across the
composed CPU. The image theorem executes the actual descriptor/stat-buffer
preparation before the complete fstat, allocation, storage initialization and
mapping/error return. It retains the original represented result, caller memory
and external world, with every-prefix safety and final-state witnesses. Current
Linux images require 410 artifact reports.

The physical continuation carrier contains native ABI/address facts and selected
storage resources. Native contracts, finite availability, selected RAM/protected
text, caller stack/TLS and error-footprint stability remain explicit. Open/retry,
once/entry and the opaque FFI interpretation remain pending. Captures cover the
exact-flags shared shim and recorded local 795 daemon. The shim stays in the TCB.

`OpenRetarget.lean`, `OpenReturns.lean` and `EntryHeaderInputs.lean` compose the
whole fetched VEX constructor in one CPU. The ELF instance executes the entry,
warm/cold once outcomes, compiled initializer, string-tag preparation, open/EINTR
loop, fstat, malloc, empty/nonempty mapping and represented mapping/error IO
return. It preserves the selected original caller memory and the exact consumed
open-response index. Safety covers every reply stream. Completion and a final
state witness require a finite EINTR prefix. The normal gate requires 450
standard-axiom artifact reports for each current Linux image.

Continuation carriers contain selected physical/native resources. The checker
derives all C bytes, C targets and C-step equations. Once dispatch and resumption
retain their original native-only transition because the CPU is equal outside
the checked shim spans. Native ABI contracts, finite native availability, chosen
RAM, protected text, stack/TLS, error-footprint stability and mapping snapshot
conditions remain explicit. Runtime representation realization and the opaque
FFI interpretation remain pending. Captures cover the exact-flags shared shim
and recorded local 795 daemon. The C shim stays in the TCB.

`ConstructorRepresentation.lean` derives the existing accessor `Represents`
relation from a successful physical constructor return, logical snapshot equality,
descriptor-length agreement and the Linux signed-size bound. The representation
survives later writes that retain the external object, native storage and mapped
payload bytes. This supplies the constructor-to-accessor memory connection.
The logical interpretation of the opaque FFI value remains an explicit pending
boundary, and the C shim stays in the TCB.

`IOSuccess.lean` packages the existing IO code, standard runtime, caller
and live-resource premises as `IOFinishInputs`. Its completion proof uses
the earlier twenty-step result with the original selected-memory predicate.
Both complete external allocation/wrapping paths continue through heartbeat,
IO allocation and normal caller return in thirty-one VEX or thirty-two
legacy C/runtime steps. The result retains the nonnull external payload,
complete header/class words, saved file-byte mapping and original caller
frame. The per-result inputs contain physical code/resource/ABI premises
and inherit the earlier runtime contracts. Whole constructor entry/loading,
remaining branch composition and opaque FFI interpretation remain pending.
The shim stays in the TCB.

`ExternalMapResources` retains the allocator's readable next CALL word and
fresh heap/stack separation across the complete actual object wrapping.
Both original wrapping theorem statements remain verbatim and project
from the stronger results. Their selected memory set can then grow to
include the new external object's twenty-four bytes. `ExternalIOFinish.lean`
uses that enlarged set for the actual heartbeat/IO allocator, derives the
first pushed-word availability and separation, and executes the complete
twenty-step success suffix. `MappedIOObjectReturn` includes the exact IO
object, nonnull external payload, complete external header/class words,
saved file-byte mapping and original constructor caller frame. The same
standard finite runtime/allocator ABI contracts are instantiated for the
grown set. No new instruction or runtime contract is introduced. Whole-entry
completion, remaining constructor resource composition and opaque FFI
interpretation remain pending. The C shim stays in the TCB.

`StatRuntime.lean` states the finite Linux x86-64 fstat boundary. The
available descriptor identifies the file model and nonnegative size. The
caller supplies its writable 144-byte native stat buffer, with the size word
at byte offset forty-eight, ordinary errno/return-stack RAM and System V
alignment. Success returns low EAX zero and the exact size word. Failure
returns minus one and positive errno. The selected memory outside the
buffer/errno destinations and the caller's saved frame survive, with ambient
thread RAM supplied as a postcondition. `fstat_call_loaded` composes the
actual CALL and complete supplied effects. `stat_result_loaded` proves the
actual int TEST/JNE for both emitted layouts, reaching allocation for zero
and the error continuation for every nonzero low int value.

`fstat_path_loaded` composes the actual CALL, supplied effect and both
result instructions in four steps. It preserves the size/errno outcome,
selected caller frame and live thread resources through the status test.

`MallocRuntime.lean` supplies finite standard C malloc effects for the full
requested byte count. Null and successful results are both represented.
Every nonnull result provides the existing `AllocReturn` writable-block,
freshness and caller-frame contract with eight-byte alignment. The selected
caller bytes, saved registers and ambient thread resources survive both
outcomes. This boundary supplies ordinary runtime/heap/return-stack RAM.
`malloc_call_loaded` proves the actual CALL and supplied effects in two steps.
The actual argument instruction passes thirty-two bytes. The fetched result
block copies the pointer into R13 and selects failure exactly for null.
`map_alloc_init_loaded` proves the five subsequent instructions read the
native file size, write exact NULL/size words into the two struct fields and
select the empty-file continuation exactly for zero. Writable separated heap
and stat-buffer RAM are explicit inputs. Caller-selected bytes survive.

`MmapRuntime.lean` supplies finite Linux libc mmap effects. Availability
associates the descriptor and requested length with the exact file byte
model, supplies the stable file snapshot and ordinary errno/return-stack
resources, and accounts for executable runtime/kernel behavior. Failure
returns the complete MAP_FAILED word and positive errno. Success supplies
ordinary readable RAM for every modeled file byte, separate from selected
caller resources. `mmap_prepared_path_loaded` proves all six actual libc
argument instructions, the fetched CALL, complete supplied effect and the
full-width comparison and branch in ten steps. It retains the mapping/errno
outcome, selected caller frame and live thread resources. Snapshot stability,
OS/ABI interpretation and RAM separation remain supplied contracts. The
constructor's close, object wrapping and complete statement still require composition.

`map_header_prepare_loaded` proves the actual pointer publication and
min(size, sixteen) computation. `map_header_bulk_loaded` proves the complete
fetched bulk-copy path for counts eight through sixteen in at most fifteen
CPU instructions. The exact first/last word stores recover every header
byte, including overlap, and preserve selected bytes outside the header.
Readable mapped source words, writable header words and separation of source,
code and selected caller RAM from the sixteen-byte destination are supplied
resources. The proof derives the second destination's readability after the
possibly overlapping first write. The initial post-once entry and string-tag
check also have actual loaded-instruction proofs. Both emitted layouts have
byte/AST/target and mutation checks. The complete constructor still requires close and object-wrapping
composition.

`map_header_small_loaded` and `map_header_tiny_loaded` prove all fetched
instructions of the four-through-seven-byte and one-through-three-byte
header paths, with bounds six and eight. The one-byte path requires no
halfword access. The exact first/last word writes recover every byte in
their bounded count range, including overlap, and retain selected outside
RAM. Three header-dispatch blocks have exact fetched comparison/test and
branch proofs. `WordZeroExtend.lean` adds the emitted MOVZX r32/r64, r/m16
encoding through the existing REX, ModRM and scalar zero-extension models.
Equality proofs preserve all earlier successful decoder and scan results.
These definitions share the assumed hardware interpretation of the listed
machine model. The emitted bytes, instruction ASTs and targets are checked
against each ELF and independent objdump output. `header_window_load` derives the required word loads from the represented
individual file bytes. `header_dispatch_all_loaded` composes the complete
positive-count selector. The three `HeaderCopyWords` theorems prove every
copied byte and preserve the descriptor, path, stack, native map pointer,
R14/R15, vectors and selected RAM. `header_copy_all_loaded` composes dispatch
and all copy paths for counts one through sixteen, with a uniform
21-instruction bound and the same close continuation. Ordinary source-byte
RAM, writable header windows, code/selected-resource separation and the
standard hardware interpretation remain explicit inputs. `header_publish_copy_loaded` composes pointer publication and count
clamping with all copy paths in twenty-five steps. It retains the complete
published pointer, original native size word, every saved byte and selected
caller RAM. The native pointer/size prefix is proved separate from the saved
header. Writable header windows follow from the supplied thirty-two-byte
native allocation. Selected original code and represented file bytes survive
pointer publication. `header_snapshot_mapMemory` connects the copied bytes,
retained mapping and external object tag/data fields to the existing
accessor `MapMemory` representation. External-object construction, close,
once integration, errors, the complete retry loop and the final constructor
statement remain open.

`CloseRuntime.lean` supplies finite Linux libc close effects for the exact
low descriptor bits, ordinary errno/return-stack RAM and the System V caller
frame. Availability/postconditions supply the standard external descriptor
effects and retained live thread resources. The int return is carried through
the frame and its C caller ignores it. `close_prepared_call_loaded` composes
the actual descriptor instruction, CALL and complete supplied effects in
three steps. `LibcCloseReturn.prepared_frame` proves the exact original SP,
selected RAM, descriptor and saved registers survive. Every constructor close
CALL target and argument block is independently checked in both emitted
layouts, with operand and CALL-displacement/target negatives. Constructor
integration remains pending.

`IOResultWords.lean` proves the exact three emitted instructions for both
success and error IO-result headers, the payload pointer, the full stored
words and the constructor tag byte. It preserves selected old RAM using
ordinary readable allocation words and separation. Both blocks are
independently checked against each ELF and objdump, with header-field,
payload-operand and width negatives. Allocation, Lean runtime header
interpretation and constructor-level composition remain supplied or pending.

`ConstructorVector.lean` adds the two emitted constructor SIMD forms,
VEX.128 VPINSRQ and legacy memory-to-XMM MOVQ. Its fetch, effects and
one-step completion proofs are kernel checked. Prefix rejection proves
equality with the earlier mixed engine on the unaffected cases. The
hardware interpretation assumes the relevant AVX/SSE2 support, the
architectural qword selector, legacy upper-bit preservation and VEX
upper-bit clearing. The ordinary memory load and vector writes reuse
Kraken operations. Each ELF's emitted form is independently byte/operand
checked, with six changed-field negatives. These instruction assumptions
follow Intel's MOVQ and PINSRB/PINSRD/PINSRQ descriptions. [Intel SDM volume 2B](https://cdrdv2-public.intel.com/858447/253667-088-sdm-vol-2b.pdf)

`ConstructorFrames.lean` proves that retained external/native/mapped byte
windows preserve the existing accessor `MapMemory`. Its tail-only frame
requires mapped-byte preservation from offset sixteen, so the original
mapped header may be rewritten after its native copy has been saved.
The earlier all-byte frame remains a corollary with its original statement.
The existing
`OpenSavedStack.lean` frame transports the saved return resources.
`IOFinish.lean` composes the complete thirteen-instruction success suffix.
It installs both IO-result words, takes the emitted short jump, checks the
saved TLS canary, restores the four saved registers and returns the full
result pointer. `IOErrorFinish.lean` proves all twelve instructions of
the corresponding error-result stores and direct normal epilogue, including
tag one and the full error payload pointer. Every post-store jump,
epilogue, canary and saved-stack load is derived from the IO store frame and supplied owned resources.
The gate checks both short jumps, their precise epilogue targets and
changed bytes, alongside the already-gated stores and full epilogue.
Writable IO storage, separation, the valid caller return frame, matching
TLS canary, executable code and hardware/runtime interpretation remain
supplied. Whole-constructor composition remains pending.

`ExternalReady.lean` proves the complete external allocation and wrapping
paths in eleven VEX or twelve legacy steps. The existing allocator
contract supplies writable words and fresh-heap separation. The proof
establishes the exact external header and class word, the existing
accessor `MapMemory` and selected caller resources. Its publication
lemma needs separation of the complete native struct and mapped tail
from offset sixteen. It adds no instruction or runtime contract.

`IOAllocFinish.lean` proves the complete IO allocation, stores and normal
return in eighteen success or seventeen error steps. The existing aligned
allocator contract supplies ordinary writable storage and fresh-heap
separation. The proof derives all future code, saved-stack and canary
loads through the CALL, allocator and store frames. `IOObjectReturn`
records the full nonnull result pointer, exact object header and payload,
constructor tag, restored System V caller and selected pre-existing RAM.
Its mapping frame retains the existing accessor `MapMemory` using the
native header snapshot and mapped bytes from offset sixteen.

`DecodeError.lean` proves the actual saved-path and low-int error-number
moves, decoder CALL and full-word result publication in five steps.
The standard Lean runtime decoder is supplied as a finite available
System V contract, with an explicit relation between its physical error
value, actual error number and borrowed path. This relation is part of
the logical FFI interpretation. The gate cross-checks both emitted
argument blocks and the decoder CALL target, rejects all changed argument
bytes and a wrong runtime target. Error-specific close/free branches,
heartbeat/once/retry composition and whole-entry completion remain
pending. The C shim remains in the TCB.

`ErrorClose.lean` proves the emitted errno capture before close and the
complete descriptor-move/capture/CALL/runtime path in four steps. The
original low-int number remains in callee-saved R12D through close.
`ErrorFree.lean` reuses the existing standard `FreeContract` to prove the
native map argument, actual CALL and finite release in three steps,
retaining the selected caller and saved error resources. The gate checks
both capture sites and constructor free arguments/target, rejects every
changed capture/argument byte and a wrong free target. The existing
standard close/free availability and external-effect assumptions remain
supplied. Connecting the locator, error decoder and full constructor is
pending. No new instruction or runtime contract is introduced.

`ErrorAlloc.lean` proves the emitted full-word error-value move to RBX,
the fixed error-result allocator guard, and its complete five-step
size/CALL/runtime/guard prefix. It derives both writable IO words, fresh
heap separation and retained caller RAM from the existing allocator
contract. The error guard has its own quoted branch displacement.
The gate checks these emitted blocks and all three heartbeat and raw
object-allocation CALL sites in each image, with exact runtime targets,
all changed argument/guard/publication bytes and alternate guard branch
conditions rejected. Error decoding and the preceding error-specific
close/free paths still require composition.

`ObjectAllocReady.lean` composes the complete external and IO allocation
prefixes in six and five steps. Each includes its fetched size argument,
CALL, finite standard allocation and all guard instructions. The existing
allocator contract supplies nonnull pointers and ordinary writable words.
The proof derives the external header and paired-pointer storage, both IO
words, heap separation and retained caller RAM through the actual CALL
store and allocator frames. No new runtime or instruction contract is
introduced. Whole-entry constructor composition remains pending.

`ObjectAllocCode.lean` proves the actual 24-byte external and 16-byte IO
allocation arguments, each fetched guard, and the size-move/CALL/runtime
composition. The guards consume the existing `AllocAbiReturn` nonnull
result. Their code RAM follows from the proved CALL store frame and
allocator preservation of selected caller bytes. Both guards quantify
over undefined AF and retain every pointer bit. `HeartbeatCall.lean`
composes the actual CALL with a supplied finite normal heartbeat return,
its System V frame and caller-selected live resources. RAX is unrestricted.
The gate independently checks all four runtime CALL sites and targets in
each ELF, both argument moves, both guard blocks and their branch targets,
with wrong-runtime targets, every changed argument/guard byte and alternate
branch conditions rejected. Standard runtime allocation and heartbeat
availability, ordinary stack RAM and hardware/loader interpretation remain
supplied. Whole-entry completion remains pending.

`ConstructorStore.lean` extends the mixed engine with the emitted SSE2
XMM-to-memory MOVQ. The instruction writes the low qword through Kraken's
ordinary eight-byte store, retaining every register, vector and flag.
Rejection preserves the earlier engine through equality proofs. The
hardware interpretation includes this SSE2 form and ordinary unaligned
writable stack RAM. `ClassLoad.lean` proves both relocated class loads
for every encoded signed displacement and full 64-bit class pointer. The
large-layout two-instruction prefix also saves and reads back that exact
word at RSP+8 while retaining selected outside RAM. The gate checks each
load's exact map_class symbol, writable global width, ELF bytes, objdump
boundary and operands, together with the emitted stack store. Wrong
globals, changed displacements and every changed byte are rejected.
The represented class word, readable global and writable stack remain
supplied resources. These MOVQ forms follow Intel's instruction description.
[Intel SDM volume 2B](https://cdrdv2-public.intel.com/858447/253667-088-sdm-vol-2b.pdf)

`ConstructorStoreBridge.lean` proves rejection at every instruction
boundary of both previously proved external-object wrappers and composes
those complete proofs with the engine that also models the class stack
save. The existing wrapping theorem statements and models are preserved.
This bridge adds kernel-checked equality and completion proofs.

`ExternalVexWrap.lean` and `ExternalLegacyWrap.lean` prove all five or six
fetched instructions in the emitted external-object wrapping blocks.
`PairWords.lean` proves each unsigned lane of the paired store and
`ExternalObject.lean` proves the exact header, tag 254, class/native pointers
and selected RAM preservation. Its `external_object_mapMemory` establishes
the existing accessor representation from the retained native mapping and
saved header bytes. The legacy class load uses the full saved word. Each
complete block and every operand is checked against its ELF and objdump,
with ten changed fields rejected per image. The existing valid writable
heap, code/resource separation, class registry, stable mapping and hardware
interpretations remain explicit. Allocation, heartbeat and guard
composition and the whole constructor remain pending.

The listed Kraken and `MochiMmap` model files define the assumed x86-64
instruction, RAM and Lean runtime representation model. Their associated
proofs are kernel-checked. Execution describes one thread over its stable,
readable owned RAM and executable code, with CET enforcement disabled. The
environment preserves the represented mapping bytes, runtime object fields
and return stack throughout a call. The covered accessor proofs rely on the
emitted instruction bytes and this hardware/runtime model.

The per-landing writer (`spec/Mochi/Disk/IxWrite.lean`, C27 S1 M7) is shell,
unverified like `Mochi/Shell/Store.lean`, and uses only that shell's calls
(`writePath`, `fsyncPath`, `truncatePath`). The protocol it follows is proved in
`Mochi/Disk/TabCrash.lean` in the crash model (`pinv_step`, `pinv_crash`,
`pinv_recover`): it appends the right cells at the end, `fsync`s, writes the
header keeping the magic, `fsync`s; after any failure it never writes that file
again and rebuilds it into a new file renamed over it; recovery, under the store
lock before any mapping, keeps the whole rows present. Trusted: that its calls
are these (the model's `Step`s), and that the cells it appends are the next
cells of the tables rebuilt from the store (`mmapcheck writer` compares the
files with the rebuilt tables after random landings and injected crashes on
Cove and Mochi).

The writer tables' base (`spec/Mochi/Disk/KeyWrite.lean`, C27 S1 M8) is shell
the same way. A landing writes nothing there; the changes after the base are
read through the mapped index (`writersLsm`, proved equal to `writersIx` in
`Mochi/Disk/KeyLsm.lean`). Every K landings it writes a new base into a new
directory, each file by `replaceTable` (new file, `fsync`, rename, `fsync` of
the directory), and only then replaces the one-line pointer file the same way,
so a crash leaves the old base or the new one. Trusted: that order, and that the
map it writes from is `mergeMap` of the mapped base and the delta (proved to be
the writers of the first b + d changes: `nextBase_getD`, `baseMap_getD`).
`mmapcheck keylsm` checks it with rebases crashed half way on Cove and Mochi.

`mochi mirror` (`spec/Mochi/Disk/MirrorCli.lean`, C27-T-D1) is shell the same
way: it fetches `GET /api/mirror` with curl, keeps each copied file's hash state
in `<file>.hstate`, and appends a reply's suffix (append, `fsync`, then the state
by `replaceTable`) only when `syncTakeH` accepts it (`Mochi/Disk/MirrorH.lean`:
`syncTakeH_some`, `syncH_ok`); a refused reply is followed by a whole fetch
checked the same way. Trusted: that order, and that the state file names the
copy it was written with (a crash between the append and the state leaves an
old state, which the next sync's file hash then refuses, and the file is fetched
whole).

The local reader's rendered tables (`spec/Mochi/Disk/RTabBuild.lean`, C27-T-D1)
are written by shell: each answer is the forge's own answer (`Api.answer`,
`Wire.toJ`) printed by the client's own text functions (`Forge.CliText`, which
`mochi log/history/blame --remote` also use), stored by `rtBuild`. Trusted: that
this file asks the forge the same questions the client does (tested byte for byte
against the client on a scratch daemon). The table format and its read are proved
(`Mochi/Disk/RTab.lean`: `rtFind_eq`, `rtFind_build`).

The reader's tables kept per landing (`spec/Mochi/Disk/RTab2.lean`,
`spec/Mochi/Disk/RTab2Run.lean`, C27-T-M2) are **tested, not yet proved**: each
answer is built from reads that are proved (the mapped index, `changeAtMS_eq`;
landspeed's per-file document and blame, `HeadDisk.docAtB_eq` with its `ordOK`
check; `Forge/CliText.lean`'s text), but the tables' layout, the per-landing update
and its recovery to `r/state` are only checked: against format 1 on every key of
Mochi and Cove, against the client on a scratch daemon, and per landing against a
full build (board C27-T-M2 has the numbers and the proof plan). Proved: a packed
text cell decodes to its span and "not UTF-8" flag (`R2.Read.spanOf_cellOf`), and
the tables written from arrays are the bytes of the list encoders
(`Mochi/Disk/CellsA.lean`). The statements still to prove are written down as
`R2.Read.ReadsOK` and `R2.Read.UpdateOK` (`spec/Mochi/Disk/RTab2Read.lean`).

`spec/c/mochi_dispatch.c` (C27-T-M2) checks for a release first (see client upgrades above). For
`log`, `history`, `blame` and `show` with `--remote URL` (no `--json`, no `--fresh`)
it execs `mread` on the local mirror when the mirror's `synced` file names URL and
is at most `MOCHI_MIRROR_MAX_AGE` seconds old (60). Trusted: that choice, and that
the mirror then answers what the server would have (the age bound is the
staleness accepted; `--fresh` asks the server).

`tools/mread/mread.c` (C27-T-D1) is listed until Kraken proves its compiled
binary against the Lean reads (C27-T-K): `lookupMG`/`orderMG`/`depsAtMG`
(`Mochi/Disk/Guard.lean`) for the index, and for the reader's tables the commands
of `R2.Read` (`spec/Mochi/Disk/RTab2Read.lean`: `log`, `history`, `blame`,
`showFile`, `showChange`, one step per C statement, with the same output and exit
codes). Places that differ from the Lean text for speed or memory: the libc-free
build makes its system calls (openat, fstat, mmap, madvise, write, exit_group)
directly; `history` keeps its sets as two fixed bitmaps; every 256 KB read from
the mappings it drops their pages (madvise MADV_DONTNEED: advice, no effect on the
bytes read), so peak memory does not grow with the answer; large values are
written straight from the mapping. Until then it is checked by a differential test
against `R2.Read` on every key of Mochi and Cove and on damaged tables, and built
under ASan and UBSan.

The reader binary proofs cover the compiled five-byte inner word helper
and every `cell.part.0` path within 11 actual instructions, under its caller's
index-overflow check. `MochiMread` proves
their equality with the existing `rdU64` and guarded `R2.Read.cell` reads,
and proves guarded cell equality with `cellM` under a signed file-size bound.
Its physical `MappedBuffer` relation describes the two-word raw C mapping
structure and its stable payload bytes. Calls require System V arguments,
a readable return stack, stable executable text and the specified readable
RAM. The inner word helper additionally requires the caller's complete
eight-byte bounds check.

The shared reader instruction engine also executes every guarded cell path.
The 42-byte `need_count` helper is proved through its real linked header
read and capacity guard. Short files return within four instructions.
Count-valid long files retain the old `R2.Read.rows bytes 1` action and
System V caller frame within thirteen instructions. The exact RAM update
is the pushed return word, separated from selected code, helper, header and
caller return bytes. The count-invalid path reaches the linked `damaged`
entry through both real CALLs within thirteen instructions. Its output
and exit effects are pending. These proofs use the existing scalar, CALL
and shared reader instruction interpretations.

The compiled 56-byte `rows` helper equals the existing `R2.Read.rows`
action on every count-valid mapped table with a positive row width.
`reader_rows_reader_refines` retains the action's output, exact quotient and
System V caller frame. Short files return within six instructions. Long
files execute the actual linked header-read CALL, capacity guard, division
and return within sixteen instructions. The exact RAM update is its pushed
return word. Selected code, payload header and caller return bytes are
disjoint from that writable stack slot. The count-invalid path is proved
through both actual CALLs to the linked `damaged` entry within fourteen
instructions. The damage handler's output and exit effects remain pending.

`machine/kraken/MochiMread/ReaderDivide.lean` models the emitted register-only
64-bit unsigned DIV. Its decoder checks the REX and ModRM fields. The model
uses the double-width RDX/RAX dividend, writes quotient and remainder to
RAX and RDX, and allows arbitrary values of all six arithmetic flags.
Zero divisors and overflowing quotients have no successful modeled
continuation. The actual zeroed high word and positive row width establish
the division bounds. Hardware fidelity of this interpretation is trusted.
[Intel DIV reference](https://intel.github.io/SDM/instruction/DIV.html)

`machine/kraken/MochiMread/ReaderEngine.lean` combines the scalar, unsigned
DIV and VEX models in `stepReader`. Per-instruction executor laws have a
kernel-checked instance for that engine. Its instruction effects extend
the earlier fill and rows engines, so their finite completion proofs also
hold in this combined engine. The static copy loop has an instruction-by-
instruction proof for it. The ELF certificates include completion, safety
and witness results for rows, copy, fill and the guarded word read under the
same reader engine.

The static reader's 36-byte `memcpy` also has a complete machine-code
contract for every machine-word length, including zero. Within `5*n+7`
instructions it copies the exact bytes, returns the destination and preserves
the System V caller frame. The selected protected memory contains its code,
source bytes and return word and is disjoint from the destination. Each
iteration executes its fetched load, store, increment, comparison and branch.

The static reader's 207-byte `memset` has a complete machine-code contract
for every machine-word length. `reader_memset_runs` covers the zero-count
return, scalar short path, optional leading 32-byte block, unrolled 64-byte
vector loop and scalar remainder. Within `5*n+100` actual instructions it
fills every destination byte with the low byte of the second argument,
returns the destination, and preserves selected protected memory and the
System V caller frame. Its protected code and return word are disjoint from
the writable destination.

The fill proof uses the explicit decoder and instruction interpretation in
`machine/kraken/MochiMread/FillVector.lean`,
`machine/kraken/MochiMread/FillDecode.lean` and
`machine/kraken/MochiMread/FillScalar.lean`. Scalar instructions retain the
pinned Kraken semantics, with an additional decoded NOT form. The VEX
interpretation models VMOVD, VPBROADCASTB, 256-bit VMOVDQU and VZEROUPPER.
The store effects equal the pinned 256-bit bit-copy operation. VZEROUPPER
retains low 128-bit lanes, clears bits 128 through 511 of ZMM0 through
ZMM15, and retains ZMM16 through ZMM31. Byte-lane and register-bank properties
are kernel checked. Fidelity of this instruction interpretation and decoding
to hardware is trusted, along with CPU support and operating-system enablement
of AVX and AVX2, the System V ABI, and stable ordinary executable and data
memory. Intel documents the broadcast and upper-register behavior.
[Intel instruction extensions](https://www.intel.com/content/dam/develop/external/us/en/documents/319433-024-697869.pdf#page=157),
[Intel instruction reference](https://cdrdv2-public.intel.com/789581/325383-sdm-vol-2abcd.pdf#page=2195)

`machine/kraken/MochiMread/ParseCode.lean` decodes the four additional
scalar forms emitted by `parse_u64.part.0`, using the pinned Kraken TEST,
unsigned MUL and signed-extension effects. Every instruction is fetched
from RAM. The complete 101-byte helper is proved for every nonempty,
NUL-terminated byte sequence. Its guarded natural-number fold accepts
ASCII digits whose value fits in 64 bits, writes the exact word and returns
one. Invalid characters and overflow return zero with unchanged RAM.
All paths preserve the System V caller frame within `19*n+10` instructions.
The proof includes the emitted high-half multiply and shift implementing
division by ten. Readable stable input and return memory, writable output,
code/output separation and instruction-model fidelity remain explicit.
The C callers' empty-input guards and command integration remain pending.

`reader_line_refines_exec` proves the entire 194-byte `line_of` helper
against the unchanged `R2.Read.lineOf` action for every bounded row with
an ordered interval. It returns both exact output words within 44 actual
instructions. Row zero completes within 21. The proof composes the real
linked word CALLs, both capacity guards, index and byte-offset arithmetic,
zero defaults, output stores, interval comparison and return. It preserves
vectors, protected memory and the System V caller frame. Each optional
word call records its actual pushed return address. The mapped change-table
descriptor is at the emitted RIP-relative location. Stable code, descriptor,
payload and return memory, writable disjoint output and spill words, the
row-index bound and the existing instruction/ABI interpretation are explicit
premises. Malformed-interval handler effects and full command integration
remain pending.

`flush_complete_world` proves the entire 84-byte `flush_out` helper over
an explicit Linux output world. An empty buffer clears its count and returns
within five instructions. Every positive partial write appends its exact
readable bytes and decreases the remaining count. Completion returns with
the count cleared, exact full output, protected RAM, vectors and the System V
caller frame. A zero or negative response follows the real failure instructions
through `exit_group(3)`, retaining an exact output prefix. Every finite CPU/kernel
prefix is safe. A live normal result equals the unchanged `R2.Read.put` action.

`SyscallArchitecture.lean` fetches the current two-byte SYSCALL opcode and
models admitted long-mode entry, the saved full flags, RCX and R11.
`SyscallReturn.lean` states Linux write and exit-group effects over the current
arguments and readable bytes. It includes arbitrary short and zero writes,
errno values 1 through 4095, and arbitrary returned RCX, R11 and arithmetic
flags. `SyscallMachine.lean` dispatches those actual opcode bytes while
preserving the existing scalar and division effects. The hardware mode,
canonical user PCs and kernel target, RF-clear full flags, CET/FRED-disabled
configuration, stable ordinary user RAM, exclusive captured output streams,
absence of fatal signal delivery, faithful Linux ABI and finite completion of
each kernel operation are explicit environment assumptions. The architectural
entry and native-return adaptation retain buzzsaw's MIT attribution. The Linux
kernel binary itself remains an environment implementation obligation.

`put_char_complete_world` proves the complete 118-byte `put_ch` helper for
every buffer length from zero through 65,536. The nonfull path appends the low
argument byte and updates the full count word in nine instructions. The full
path flushes every positive partial-write prefix before inserting the character
and setting count one. Both paths preserve protected RAM, vectors and the
System V caller frame. Zero and errno replies execute `exit_group(3)` with an
exact emitted prefix. Every finite CPU/kernel prefix is safe. A returning
result represents the unchanged `R2.Read.put` action over observed stdout
followed by the exact pending buffer. Writable disjoint byte/count slots and
the stated Linux/hardware assumptions remain explicit. `SyscallFetch.lean`
proves dispatch from just the two current opcode bytes at either syscall site.

`put_string_world` proves the entire 148-byte `put_str` helper for every
finite NUL-terminated byte sequence and every initial pending-buffer length
from zero through 65,536. The source loop has no fixed length bound. Each
nonfull iteration appends exactly one source byte, updates the complete count
word and loads the next byte. A full buffer passes through the real partial-write
loop before slot-zero insertion. Returning calls preserve selected source/code
RAM, vectors and the System V caller frame. Zero and errno replies execute
`exit_group(3)` after an exact output prefix. Every finite CPU/kernel prefix
is safe, and the completion proof supplies an inhabited final state.
The returning observation over stdout and the exact pending buffer equals
the unchanged `R2.Read.put` action. UTF-8 inputs also refine `R2.Read.putS`.
The source representation includes its readable final NUL and requires its
preceding bytes to be nonzero. All source, code and return-stack bytes are
selected separately from the writable 64 KiB buffer and eight-byte count word.
The existing Linux/hardware assumptions remain explicit.

`ScalarFallback.lean` extends an explicitly unsupported CPU boundary while
preserving every successful original CPU and Linux output-world postcondition.
`StringCode.lean` retains the parser's scalar forms and adds the emitted
three-byte R9-byte TEST encoding. `StringCpu.lean` proves selection of both
actual TEST sites from loaded current bytes. `ScalarExecutor.lean` retains
exact existing scalar and division effects. `StringMachine.lean` binds the
additional pinned Kraken effects to the established Linux output model.
Hardware fidelity of these interpretations remains an assumption.

`NumberComplete.lean` proves the complete 270-byte `put_u64` for every native
64-bit unsigned argument and every initial pending length from zero through
65536. The ten actual entry instructions save RBX, initialize the digit count
and select the red-zone scratch array. The emitted reciprocal MUL and high-word
shift compute exact division by ten. Every scratch iteration computes the exact
ASCII remainder, stores it and follows the actual quotient back edge. The
complete array is the reverse of the unchanged Lean decimal UTF-8 representation.
Its twenty-byte bound follows from the full UInt64 range.

The actual output-entry instructions load the pending count and native
addresses. Every descending source iteration performs both exact output stores,
with arbitrary positive partial writes and zero/errno `exit_group(3)` handling.
The real POP and RET reload the original saved RBX and return address. Every
finite CPU/kernel prefix is safe and a final result is inhabited. Every returning
call refines `R2.Read.putS (toString argument.toNat)` through stdout plus the exact
represented pending buffer. Selected original RAM, vectors and the complete
System V return frame are retained.

`NumberNativeResources.lean` states initial RAM and stage permissions explicitly.
Generation retains code, the saved word, the original return stack and the
complete pending buffer/count while writing the twenty scratch bytes. Output
retains selected caller RAM, code, the saved word, return stack and scratch bytes
while writing the 64 KiB buffer and count word. Entry, generation and output
invariants are derived from those initial resources. `NumberDecoder.lean`
retains successful string decodes, reuses the pinned register-stack decoder and
adds the emitted R9 unsigned MUL. `NumberMachine.lean` retains successful earlier
scalar/division and Linux output postconditions. The pinned instruction model,
Linux ABI, admitted mode/configuration and canonical syscall PCs remain assumed.
The RAM interpretation must reflect stable ordinary mapped executable/data
memory, with the declared readable and writable regions and separations. Output
streams are exclusive, fatal signals are absent and kernel calls complete in
finite time. Local compiled captures are checked. Deployed capture, complete
reader commands, remaining syscall/error effects, inflate, Darwin and opaque
shim FFI interpretation remain pending. Both C components are in the TCB.


### Admitted escaped spans in the raw-syscall reader

`SpanProjection.lean` proves that the 189-byte `span_of.part.0` returns the
unchanged `R2.Read.spanAt` result for an escaped cell whose mapped table has a
valid count and contains its selected row. All 47 native steps are included,
with three actual word CALLs and RETs, both output stores, the complete native
flag result, original caller and vector frames and selected original RAM.
The cell windows and no-wrap arithmetic follow from those initial mapped bytes
and row bounds. Every finite CPU prefix is safe and a final result is inhabited.

`SpanBitReset.lean` models the emitted register-only `BTR RDX,63`. It clears
bit63 and puts the prior bit in CF. OF, SF, AF and PF range over every undefined
value. Current Intel specifies that ZF is preserved. The model conservatively
allows either ZF value, and every proved postcondition covers both outcomes. `SpanCpu.lean` selects this decoded effect after the original
scalar dispatcher rejects it. The Intel instruction-model fidelity and stable
ordinary mapped memory with the declared separations remain assumed. The model
uses the current Intel instruction reference. The initial note used an older
description that included ZF among the undefined flags. The conservative model
definition and every theorem statement are retained. A private specialization
check also verifies the preserved-ZF case. [Intel BTR reference](https://intel.github.io/SDM/instruction/BTR.html)

The whole-ELF facts cover placement, simultaneous code/helper loading, the
linked helper target, admitted-row refinement, prefix safety and a final
witness. All 146 earlier ELF theorem headers are retained. Independent objdump
checks cover 47 instruction boundaries and reject 105 branch-condition changes
and 26 changed operand, address, return, target or BTR fields. A changed BTR
opcode in the whole ELF is rejected by the span byte certificate. Complete commands, inflate, Darwin, deployed capture and opaque shim FFI
interpretation remain pending. Both C components remain
in the TCB.

### Fixed damaged-table diagnostics

`ErrorDamagedProjection.lean` composes the 19-byte `damaged` wrapper, the
nine-byte `die` wrapper and the fixed-string path in the 152-byte `die3`. Both wrapper CALLs, all three prologue PUSH instructions and the actual
flush, string and newline CALLs use their emitted return words. The flush proof
establishes preservation of R8 from the native instructions, which retains the
first message pointer across that call. The string proof carries every mapped
buffer byte through its return, supplying the following newline store.

The stderr loop handles arbitrary positive partial writes. Status-4 completion
retains logical stdout and writes the exact unchanged `R2.Read.damagedMsg`
plus a newline. Zero and errno replies exit with status 3 and the exact prefix
already emitted on stdout or stderr. Every finite CPU/kernel prefix is safe,
and the complete execution has an inhabited final result. `damaged_native_spec`
relates a status-4 completion to the unchanged `R2.Read.damaged` action.

Resources declare the original readable/writable stack, selected RAM, initial
buffer/count relation, byte separation and admitted Linux syscalls. The wrapper
resource predicate includes the explicit two-CALL return-word stores computed
from initial RAM. The proof executes both CALLs before using that predicate.
The prologue resource adapter derives all later resources from the original
RAM with its deterministic register projection. The original-RAM and complete
table-caller corollaries below discharge these wrapper and caller resources.

`ErrorDecoder.lean` adds the emitted MOVSXD form to the existing decoder.
`ErrorWorld.lean` extends explicitly unsupported CPU effects and preserves all
established successful CPU effects and Linux transitions. PUSH and MOVSXD use
the pinned Kraken instruction effects. Hardware fidelity, System V and Linux
ABI behavior, stable ordinary RAM, exclusive stream ownership, finite kernel
calls and freedom from fatal signals remain explicit assumptions.

The whole-ELF facts check all three sized functions, their linked helper
addresses and the 54-byte NUL-terminated diagnostic in its file-backed
read-only segment. Execution statements retain the declared physical resource
bundles. Independent objdump checks cover 53 additional instructions and reject
123 alternate branch conditions. Seventy register, address, immediate, target
and syscall mutations are rejected, together with four whole-ELF mutations.
The first rejected theorem is checked for each altered code or message quote.
Rejected files contribute zero axiom reports.

Complete commands, remaining error/syscall cases, inflate, Darwin, deployed
capture and the opaque shim FFI interpretation remain pending. Both C
components remain in the TCB.

### Complete mapped-table caller paths

`ErrorFlatDamaged.lean` derives the diagnostic wrapper's two return-word
stores from resources stated over original RAM. `ErrorRowsCompleteWorld.lean`
and `ErrorCountCompleteWorld.lean` compose all native `rows` and `need_count`
branches with this handler. Every mapped table at positive row width follows
the unchanged `R2.Read.rows` action, including short files and malformed counts.
The void count validator preserves the unchanged width-one validation action.

`SpanErrorWholeWorld.lean` covers every escaped mapped span. Both short-file
guards, the long-table count guard and the selected-row guard execute their
actual branches and CALLs through the complete fixed diagnostic. Valid rows
execute the three word CALLs, both output stores, BTR and RET. The result
retains the unchanged `R2.Read.spanAt` action and the caller/RAM/vector frame.
All finite CPU/Linux prefixes are safe and every admitted input has an
inhabited native return or diagnostic outcome. Status-4 diagnostic completion
matches the old error and its message. I/O failure has the explicitly modeled
status-3 result with the exact emitted prefix.

The physical premises declare mapped bytes, readable stack words, writable
output slots, initial buffer/count relation, ownership, byte separation,
exclusive streams and admitted finite kernel transitions. Resource transport
requires the preserved stack pointer while deriving the effects of the
callers' scratch-register changes and return-word writes. It introduces no
specification or theorem-header change. `SpanErrorCpu.lean` combines the
established error engine with the existing conservative BTR effect and proves
that every earlier error-engine transition remains admitted. Hardware/model
fidelity, System V/Linux ABI, stable ordinary RAM and freedom from fatal
signals remain assumptions. The BTR effect still covers both ZF values.

Whole-ELF contracts use the quoted text load for the caller code and check
all three backward diagnostic targets. Existing instruction/operand/branch
and whole-ELF mutation checks are retained. Complete commands, remaining
error/syscall cases, opaque shim FFI interpretation, deployed capture,
inflate and Darwin remain pending. Both C components are in the TCB.


### Complete line intervals and initial slice paths

`LineErrorWholeWorld.lean` composes every admitted `line_of` interval with
its native caller return or the complete reversed-interval diagnostic. Both
word CALLs, the comparison, output stores and RET retain the unchanged
`R2.Read.lineOf` action and selected caller RAM. `LineErrorBounds.lean`
derives the existing address bound from the old five-cell count guard, an
in-range row and a mapping shorter than 2^64 bytes. Every finite CPU/Linux
prefix is safe and each admitted input has an inhabited final result.

`PutSliceDamageWorld.lean` executes the four native register-save PUSHs,
both bounds guards and the actual diagnostic CALL for every malformed
slice. Its resource bundle states the original five readable stack words
and original-RAM diagnostic resources. `PutSliceDamageSpec.lean` retains
the unchanged `R2.Read.putSlice` error action. Status 4 preserves logical
stdout and the exact fixed diagnostic. The modeled status-3 I/O failure
retains its exact emitted prefix.

`PutSliceZeroComplete.lean` executes all 27 instructions from the native
slice entry through RET for an admitted empty slice with the existing touched
counter at most 262143. It needs four register-save words and the original
caller return word. The proof derives all four saved words, the exact counter
load, ADD-zero flags and store, the zero-length branches, four POPs and RET.
The store of the loaded word preserves the whole memory. The resulting
caller frame retains selected original RAM and vector registers.
`PutSliceZeroWorld.lean` matches the unchanged successful empty `putSlice`
action while preserving the live output world and proving all-prefix safety
and an inhabited native caller return.

The whole-ELF contracts quote the complete 837-byte slice function, derive
its caller bytes from the checked text load and check the actual diagnostic
target. Independent objdump checks cover the 28 instructions used by the
malformed and admitted empty paths. They reject 90 altered branch conditions,
28 altered instruction rows and a whole-ELF counter-store mutation. All
207 preceding ELF theorem headers are retained.

Physical mapping, stack, counter, ownership and separation premises remain
explicit. Hardware/model fidelity, the System V/Linux ABI, stable ordinary
RAM, exclusive output streams, finite kernel calls and freedom from fatal
signals remain assumptions. Successful nonempty slices, empty slices that
trigger mapping maintenance, complete commands, remaining errors/syscalls,
opaque shim FFI interpretation, deployed capture, inflate and Darwin remain
pending. Both C components are in the TCB.


### Complete bounded positive buffered slices

`PutSliceSmallSpec.lean` proves the complete emitted `put_slice.isra.0`
caller return for positive lengths up to 32767 when pending size plus length
is at most 65536 and touched count plus length is at most 262143. The actual
four PUSHs, both bounds guards, source LEA, touched-counter load/ADD/store,
capacity CMOV, every byte-loop instruction, pending-count store, four POPs
and RET execute from resources stated over original RAM. A full buffer on
return is included.

The returned physical buffer is exactly the old pending bytes followed by
the old byte-array extraction. The touched and pending count words have
their exact nonwrapping sums. The proof retains selected original RAM, all
saved words, the System V caller frame and vector registers. Live stdout
followed by the represented pending bytes realizes the existing
`R2.Read.putSlice` action. All finite native prefixes are safe and a complete
return is inhabited.

The proof reuses the existing word-store and byte-array fragment lemmas.
It introduces 108 standard-axiom library reports over 31 modules. Whole-ELF
loaded-memory completion, safety, witnesses and old-action refinements retain
all 227 preceding ELF theorem headers. Independent objdump checks at this milestone cover
all 50 instructions used by the proved slice paths and reject 135 branch
condition changes, 51 instruction/operand changes and counter-store and
conditional-move whole-ELF mutations.

Original mappings, readable/writable stack and buffer, represented pending
bytes, ownership and separation remain explicit premises. Hardware/model
fidelity, System V/Linux ABI, stable ordinary RAM and exclusive streams remain
assumptions. Captures are local. Large direct writes, mapping maintenance, complete
commands, remaining errors/syscalls, opaque shim FFI interpretation, deployed capture, inflate
and Darwin remain pending. Both C components are in the TCB.


### Bounded positive slices with inline flushing

`PutSliceBufferedComplete.lean` proves the complete emitted
`put_slice.isra.0` for every positive length through 32767 and every
represented pending-buffer size through 65536, under the existing source
bounds and touched count plus length at most 262143. The actual native
entry, capacity calculations, byte copies, pending-count stores, inline
write loop, four POPs and RET execute from original physical resources.
Buffers already full at entry and buffers that fill during the call are
included. Every positive partial write advances the exact output prefix.
Zero progress and write errors follow the native exit_group(3) path.

Successful native stdout followed by the represented pending bytes equals
the unchanged `R2.Read.putSlice` action. The returned pending size is at
most 65536. Selected original RAM, saved words, the System V caller frame,
vector registers and the exact nonwrapping touched-counter sum are retained.
Every finite native prefix is safe and a complete result is inhabited.
The I/O-failure result gives the exact prefix of the old logical output.

The mapped source is separated from the pending-count word updated between
the two copies. Original mappings, readable/writable stack and buffer,
represented pending bytes, ownership and separation are explicit premises.
Hardware/model fidelity, System V/Linux ABI, stable ordinary RAM,
exclusive streams and finite kernel calls are assumptions. Captures are
local. Both C components are in the TCB.

This extension adds 167 standard-axiom library reports over 55 modules.
The reader gate requires 1956 library reports and 244 whole-ELF reports,
with all 233 preceding ELF theorem headers retained. The same 837-byte
function quote has 79 selected instruction ASTs checked against objdump,
228 rejected branch-condition changes and 80 rejected instruction/operand
changes. All 19 whole-ELF mutation cases are required, including the inline
write opcode and post-flush conditional move. Large direct writes, mapping
maintenance, complete commands, other errors/syscalls, the opaque shim FFI
interpretation, deployed capture, inflate and Darwin remain pending.


### Bounded direct mapped-source slices

`WidePutSliceLargeComplete.lean` proves the complete emitted slice for
lengths 32768 through 262143, every represented pending size through
65536 and touched count plus length at most 262143. The mapped source is
separated from the pending-count word. The actual entry includes four
PUSHs, source bounds and length guards, touched-counter read/ADD/store,
empty or nonempty pending flushing, immediate pending-count clear, direct
mapped-source writes, every positive partial reply, four POPs and RET.

Success returns an empty physical pending buffer and the exact updated
counter, preserves selected original RAM and the caller/vector frame,
and equals the existing `R2.Read.putSlice` action. Zero progress and
write errors take the actual status-three exit with exactly the emitted
prefix of the old logical output. Every finite prefix is safe and a
complete result is inhabited.

The larger-request Linux output relation accepts writes through 262144
bytes. This covers the reader's maximum chunk size. An explicit theorem
admits a full successful write for every readable request in this range.
The relation includes all earlier transitions and agrees exactly with the
earlier relation when the requested count is at most 65536. That earlier
limit suffices for the buffered-slice paths. The direct proof uses the
larger-request relation for both its success and failure cases.

This extension adds 161 standard-axiom reports in 43 modules and three
loaded ELF contracts. The reader gate requires 3652 library and 340
whole-ELF reports, retaining all 244 preceding theorem headers. The same
837-byte quote checks 117 selected objdump ASTs, 367 slice branch changes,
118 slice instruction/operand changes and six slice whole-ELF mutations.
All 21 whole-ELF mutation cases are required.

Mapped resources, readable/writable stack and buffer, ownership and
separation, hardware/model fidelity, System V/Linux ABI, stable ordinary
RAM, exclusive streams and finite kernel calls are explicit premises.
Captures are local. Both C components are in the TCB. Mapping
maintenance, lengths starting at 262144, full commands, remaining
syscalls/errors, opaque FFI, deployed capture, inflate and Darwin proofs
continue.


### Native cache-advice maintenance

`AdviceDispatchComplete.lean` proves the actual function entry through
its positive-body dispatch at offset 235, including either touched-counter
guard outcome and the entire optional mapping-advice loop. It derives the
source pointer and length, executes all four PUSHs and every descriptor
load, visits each represented mapping and resets the counter after advice.
The physical counter is bounded by 262143 at completion. The live source,
stack, caller registers awaiting POPs, vector state and output streams are
preserved. Scratch registers can change during advice. Every finite prefix
is safe and completion is inhabited. The standalone tick and advice entry
points have the same checked completion guarantees.

The Linux syscall extension covers raw syscall 28 with
`MADV_DONTNEED=4`, every successful return and every errno 1..4095. It
contains every preceding output transition and agrees with that relation
at every other syscall number. Ordinary memory stability across advisory
calls is an explicit OS fidelity assumption. The represented descriptors
must describe read-only mappings with immutable backing files and no
private dirty pages. The model abstracts page-cache eviction and later
faults while preserving the ordinary bytes observed by the program.
Descriptor readability after the initial native saves and counter store,
at most 24 opened entries, finite admitted kernel calls and the established
hardware/System V assumptions remain explicit premises.

This extension adds 94 standard-axiom library reports in 33 modules and
nine loaded-ELF contracts, including the original function entry. The gate
requires 3652 reader library and 340 reader ELF reports. The same 837-byte
quote checks 133 selected objdump ASTs, 397 slice branch changes and 134
slice instruction changes. It also rejects a changed advisory syscall
opcode. All 22 whole-ELF mutation cases are required. The original 247 ELF
theorem headers remain exact.

Complete positive output-body and return composition after maintenance is
proved in the following extension. Lengths starting at 262144, full commands,
opaque FFI, deployed capture, inflate and Darwin proofs continue. Captures are local. Both C components
remain in the TCB.


### Complete positive slices with cache maintenance

`BufferedAdvicePositive.lean` proves the complete original `put_slice`
for positive lengths 1..262143, every represented pending-buffer size
through 65536 and every initial touched counter through 262143. Both native
touched-counter branches and all optional advice iterations run before
the output strategy. The proof includes fitting copies, a full-buffer
flush followed by a copy, overflowing buffers with two copies, direct
writes, every positive partial write, exact exit-3 prefixes and the four
POPs and RET. Successful stdout together with the represented pending
bytes equals unchanged `R2.Read.putSlice`. Original retained RAM, saved
callee registers, vectors and the physical count/counter words satisfy
the complete return contract.

New input and result predicates equal their unchanged preceding
predicates under the preceding sum bound. The physical touched counter
is the exact native sum when it is at most 262143 and zero after
maintenance. Intermediate live-register frames retain the fields needed
by the actual saved-register restoration. The canonical-code wrappers
derive all syscall admissions from legal SYSCALL mode, the canonical code
span and canonical LSTAR. The fixed-address ELF contracts discharge that
code-span bound with kernel evaluation.

The immutable read-only backing, no private dirty pages, readable
post-save/store descriptor table, at most 24 represented mappings,
finite kernel calls, source/count/stack and destination separation,
exclusive streams and existing hardware/System V/Linux fidelity premises
remain explicit. OS write failures retain the exact logical-output
prefix and status 3.

This extension adds 147 standard-axiom reports in 49 modules and six
loaded-ELF completion, safety and witness contracts. The reader gate
requires 3652 library and 340 ELF reports. All 256 preceding ELF theorem
headers remain exact. The same 837-byte quote, 133 selected AST rows,
397 slice branch negatives, 134 instruction negatives and 22 whole-ELF
mutants remain required.

Repeated chunks for lengths starting at 262144 are proved in the following
extension. Full reader commands, opaque FFI adequacy, deployed capture,
inflate and Darwin remain pending.
Captures are local. Both C components are in the TCB.


### Complete repeated-chunk slice output

`ChunkOriginalComplete.lean` proves the original `put_slice` entry for
lengths starting at 262144 through its pending-buffer flush, physical
count clear, repeated native chunks, cache maintenance and four POPs and
RET. Each chunk is the actual unsigned minimum of the remaining length
and 262144. Every partial write, advice reply and loop backedge is covered.
Successful output refines unchanged `R2.Read.putSlice`. Native write
failure retains the exact prefix of pending bytes followed by the selected
source bytes, stderr and status 3.

The return contains the actual native touched counter and proves its bound
of 262143. Its closed-form remainder is pending. Descriptor readability
is required after every touched-counter overwrite on the actual RAM after
the prologue and count clear. Repeated stores collapse to a single overwrite,
preserving code, source, caller slots and every retained address outside
the counter. Stable read-only immutable backing, no private dirty pages,
at most 24 mappings, finite Linux completion, source/count/counter/stack
separation, exclusive streams and hardware/System V/Linux fidelity remain
explicit assumptions. Canonical code, legal mode and LSTAR derive the
five syscall admissions.

This extension adds 258 standard-axiom reports in 65 modules and six
loaded-ELF completion, safety and witness contracts. The reader requires
2616 library reports and 268 ELF reports, with all 262 preceding ELF
theorem headers retained. The original 837-byte quote is checked at all
204 instruction boundaries, with 580 branch-condition negatives, 205
instruction negatives and 25 whole-ELF mutants.

Full reader commands, text conversion, opaque FFI adequacy, deployed
capture, inflate and Darwin remain pending. Captures are local. Both C
components remain in the TCB.

The normal Kraken gate compiles the documented raw-syscall static build,
quotes its whole ELF into Lean, checks symbol placements and bytes, and proves
loaded-memory completion, safety and result witnesses for those paths.
It requires 2358 standard-axiom library reports and 262 ELF reports, plus independent
objdump checks and byte, operand and branch-condition rejection checks. The
copy and fill checks also reject altered branch targets and whole-ELF bytes.
String output checks all forty instructions and both current syscall opcodes,
rejects 123 alternate branch conditions and 46 changed operands, targets or
syscall rows, and rejects a changed whole-ELF exit opcode. All 123 earlier
reader ELF theorem headers are retained. Numeric output checks all 63 instruction
boundaries and both syscall opcodes, rejects 107 alternate branch conditions and
70 operand, target, return or syscall mutations, and rejects a changed whole-ELF
MUL operand. All 135 preceding reader ELF theorem headers are retained.
The fill checks independently parse all 55 scalar and vector instructions and
reject 182 alternate branch conditions and changes to vector operands, store
addresses, loop increments, complement registers and upper-register clearing.
The rows checks also reject altered divisors, operand widths, capacity
arithmetic, header offsets, branch and linked CALL targets, and a whole-ELF
DIV operand. Count validation independently checks all twelve scalar instructions,
rejects thirty alternate branch conditions, nine changed operands or targets,
and a changed whole-ELF branch byte. Decimal parsing checks all 32
instruction boundaries, rejects 76 alternate branch conditions, nineteen
changed operands or targets, and a changed whole-ELF MUL operand. Line intervals
check all 47 instruction boundaries, reject 168 alternate branch conditions,
34 changed operands or targets and a whole-ELF changed LEA displacement.
Flush output checks all 23 instructions, including both current syscall
opcodes, rejects 77 alternate branch conditions, 27 operand/target/syscall
changes and a whole-ELF changed syscall opcode. Buffered-character output checks
all 31 instructions, rejects 61 alternate branch conditions, 35 syscall, operand
and target changes, and a whole-ELF changed function-end syscall. Existing
scalar effects are reused. Caller cell-index overflow checks, command algorithms, remaining
remaining error-handler/syscall effects and inflate remain pending. `tools/mread/mread.c` stays in the TCB.

## Test drivers (not shipped)

`spec/Mochi/Foot/Check/MergedView.lean` (`viewmergedcheck`) builds private
multi-head fixtures and compares complete batch, server and HTTP replies,
including text/JSON, differing insertion/frontier order and refusal cases.
It never writes the canonical store and adds no trusted entry.

`spec/Mochi/Foot/Check/LocalRR.lean` (`localrr_readercheck`) compares complete compact historical-root and file snapshot values and P7 cold row tables on private stores. It never writes the canonical store and does not ship; it adds no trusted entry.

`spec/ReplanCheck.lean` (`replancheck`) compares complete encoded plans with
the original planner before and after an intervening committed batch, including
retained-analysis packet round trips and an overlapping-document control.
It reads frozen production fixtures and writes only its separate evidence directory.

`spec/LandCost.lean` (`landcost`) profiles a reconstructed landing on a loaded
private production copy, forcing each result before its clock read. It does not
modify the input store or walk a source workspace. Its test-only helper
`spec/C27LandReadsBaseline.lean` retains a call site compiled before the indexed
declaration reader's compiler equality, so `landcost STORE TARGET readers`
compares the original native reader with the indexed reader on fresh span
tables and checks the complete read lists for equality. Neither driver ships.

`spec/CkptProf.lean` (`ckptprof`) sizes and times the checkpoint a clone
receives (C27-R-clone-ckpt): it loads a store copy, builds the checkpoint, reports
each field's encoded bytes and the whole reply body, and with `--decode FILE`
reports what a client pays to decode one. Every size is read off a forced
`ByteArray` inside the clocked region. It reads a store and writes nothing. Does
not ship.

`spec/PathCacheCheck.lean` (`pathcachecheck`) compares the original file lookup
with the shared caches, including the footprint adapters, and checks duplicate,
missing and empty paths. `spec/PathCacheRequests.lean` (`pathcacherequests`)
generates fixed refresh/status requests and a replay of the cpfix2 resolve from
a private store copy, and verifies responses with the original protocol decoder. Both are evidence and do not ship.

`spec/GitTest.lean` (`gittest`), `spec/ImplCheck.lean` (`impl_check`, the
randomised differential checks), `spec/Prof.lean` (`prof`, phase timings) and
`spec/LandProf.lean` (`landprof`, the phases of `mochi land`),
`spec/ConfProf.lean` (`confprof`, the parts of `mochi conflicts`),
`spec/ItemsProf.lean` (`itemsprof`, the terms of `itemsC` on a loaded state),
`spec/LoadedReadCost.lean` (`loadedreadcost`, forced whole-output comparisons
and phase timings for the loaded everyday CLI reads),
`spec/CloneCost.lean` (`clonecost`, forced full-history client validation phases),
`spec/FactsCheck.lean` (`factscheck`, C17's axiom, text-reader and
incrementality checks), `spec/ReadCheck.lean` (`readcheck`, the capture hook's
read set), `spec/MogiProf.lean` (`mogiprof`, import timings),
`spec/ExportProf.lean` (`exportprof`, the phases of `mogi export`), `spec/HistDump.lean`
(`histdump`, the compression benchmark's layouts) `spec/LinkShimTest.lean`
(`linkshim_test`, the Cove link shim's tests) and `spec/MmapCheck.lean` with
`spec/MmapCheckMain.lean` (`mmapcheck`, the mmap shim's differential tests, with `tools/mmap/`) read files and print results; they
are evidence, not part of any binary.

`spec/Mochi/Foot/Check/P1.lean`, `spec/Mochi/Foot/Check/P2.lean`,
`spec/Mochi/Foot/Check/P3.lean`, `spec/Mochi/Foot/Check/P4.lean`,
`spec/Mochi/Foot/Check/P5.lean`, `spec/Mochi/Foot/Check/P6.lean`,
`spec/Mochi/Foot/Check/P7.lean` and `spec/Mochi/Foot/Check/P8.lean`
along with `spec/Mochi/Foot/Check/P7b.lean` (`footcheck_p7b`)
are the C27-S4 footprint comparison drivers (`footcheck_p1` through
`footcheck_p8`). They compare footprint plans with the loaded-state plans.

`spec/ResolveCostCheck.lean` (`resolvecostcheck`) compares complete resolve
plans with the original and a proved-equal reference, including retries and
refusals, and records Cove timing and memory. It does not ship.

`spec/ResolveProfile.lean` (`resolveprofile`) captures a resolve on a private
production copy and forces phase outputs before reading the ending clock.
Its retained pre-optimization body is proved equal to the reference planner;
small cases compare complete action and memo packets, including retries,
unknown IDs, duplicate IDs and refusals. It never writes the input store and
does not ship.


`spec/SmallLandProfile.lean` (`smalllandprofile`) generates a single README-line
edit from a private store head, emits an exact matching historical flag table,
and forces the complete small-land phases and planner packet inside IO clocks.
Its `check` compares changed-root lists with the original function body on
missing paths, duplicate/reversed files, empty/malformed line lists, newlines
and arbitrary bytes. It never writes the input store and does not ship.
Its `p4-semantics` mode (`spec/Mochi/Foot/Check/P4Semantics.lean`) checks which
proofs P4 drops and refuses to drop on stores in memory, and times the rule.
It also retains the original fused base-tree body, compares both complete
projections on malformed and ordinary operation lists, and forces paired
tree-analysis timings. The shipping indexed variant is proved equal for
every operation list (`BaseScanIndexed.tree_eq`); it adds no trusted entry.
The reply/context continuation compares the original and sparse own-file
checks, including nonempty dropped results. Opaque IO references retain
inputs across phase clocks. `contextNs` stores the complete context before
the ending nanosecond clock; a linked-call check verifies clock order and
the shipping reply's sparse-check call. These remain nonshipping diagnostics.
The P4 continuation follows the current `guardedU` planner, retains both
preflight and memo inputs across the clocks, and compares complete old/new
P4 results. Its independent original comparator is not a compiler-rewrite
target. The matrix includes actual contested-proof replacement, arbitrary
bytes/IDs and malformed/missing path and text inputs; native call checks
cover both P4 callers and the existing byte-array equality primitive.


`@[csimp]` lemmas (`LSnap.apply_eq_applyF`, `FState.submit_eq_submitF`,
`Agent.addC_eq_addCF`, `Agent.declReads_eq_declReadsF`, `Agent.spanIn_eq_spanInF`,
`Agent.landChecked_eq_landCheckedF`, and the loops that keep the read side's
stack shallow: `Codec.decN_eq_decNTR`, `Agent.expandEditsF_eq_TR`,
`Repo.group_eq_groupTR`, `FL.withRank_eq_withRankTR`, `Json.enc_eq_encFast`,
`Wire.encode_eq_encodeS`, and `Impl.instDecidableEqList_eq_decEqTR` /
`Impl.hasDecEq_eq_decEqTR`, core's `List` equality as a loop, so comparing a
whole store file does not overflow the stack)
make the compiler run a faster function in place of a reference one; each is a
proved equation between the two constants, so nothing is added to the TCB.

## Disk for parallel fleets (`spec/Mochi/Shell/Cas.lean`, `spec/Mochi/Shell/Disk.lean`, `docs/disk.md`)

Workspace-name admission is the additive policy in `Impl/Agent/WsNewGuard.lean`.
`runOn_live_no_effect` proves that the complete default creation command has
no store appends, checkout writes/removals or audit appends when its name is
reserved, for arbitrary inputs, stores and requested bases (including multiple
heads). `runOn_unknown_no_effect` fails closed on an unverified registry.
`runOn_adopt_eq` and `runOn_fresh_eq` identify admitted commands with the
unchanged `runAOn`; adoption still protects existing local checkouts.
`registered_active` and `removed_inactive` cover the existing audit steps.
All proofs use only the standard three axioms. The existing protocol has no
separate authenticated client holder ID: every live reservation requires an
explicit `--adopt` or `--from` to reuse, including one's own legacy reservation.

`Shell/WsNewGuard.check` reads and validates `.mochi/events.jsonl`; missing
means an empty registry, while malformed or unreadable data refuses. Trusted
boundaries are filesystem I/O, the existing audit appends and store locking.
Local loaded/mapped commands check under the store lock; socket activation
checks under its lock; both serve readers check in the sole commit lane,
before accepting even a speculative checkout reply. The registry sample and
the admitted command's audit append must remain serialized. Explicit remote
intent is the exact `mochi-adopt=1` query field, interpreted only for creation;
ordinary and older protocol clients have the safe default. This is reservation
admission, not authentication or protection against editing the store manually.

`workspace rm` admission is the additive policy in
`Impl/Agent/WsRemove.lean`; the existing `runAOn` and status definitions are
unchanged. `status_value` connects the base comparison to the existing JSON
status output. `runOn_unlanded_no_effect` proves that the complete default rm
command has no removals, writes, store appends or event appends when that
comparison finds a changed, added or deleted file. `runOn_discard_eq` preserves
the original command under explicit discard. Only the standard three axioms
are used. Main runs read-only status with the selected local/remote reader,
decodes its JSON, and calls the same proved `refusal` before dispatching rm.
After admission, both input readers call `removeInputB` to read just the base
marker and clock. The wire format is unchanged. `Remote.RemoveInput.command_eq`
preserves the entire command with status computed on the original files.
`Remote.RemoveInput.plan_eq` preserves the daemon plan, including its audit
event and the client's removal action, for any snapshot.
Trusted boundaries remain process execution, filesystem reads, JSON/UTF-8 I/O,
and execution of the admitted actions. The workspace must not be concurrently
edited between its status sample and removal, as with gc's status sample.
Unknown/failed status refuses; gc forwards its explicit discard opt-in.

| Piece | What it does, unproved |
|---|---|
| `cloneFile`, `linkFile`, `freeBytes` (`c/mochi_fs.c`) | `clonefile(2)` on macOS, `ioctl(FICLONE)` on Linux (false, leaving no file, where the file system cannot clone); `link(2)`; `statvfs` free bytes. |
| `Cas.materialize f b` | Makes `f` hold exactly `b`: under 8 KB, with `MOCHI_CAS=0`, or if anything fails, a plain write; else the blob for `b` (an existing blob is used only if its bytes equal `b`, else it is rewritten; new blobs are written through a rename and made read-only), cloned to a temporary name, made writable, renamed over `f`. Never a hard link. |
| `Cas.putBytes`, `Cas.putFile`, `Cas.placeBlob` | Add bytes or a file to the cache (a file by clone, checked against its SHA-256 after cloning); place a blob at a path by clone, or by hard link only when asked (`linkSafe`: `.olean`, `.ilean`, `.olean.private`, `.olean.server`, `.ir`, `.ir.sig` and `.c`, which Lean replaces rather than writes into; checked on v4.34.1 by `tools/multilean_test.sh` section 6 and by hand on v4.37.0-rc1: a rebuild over linked outputs leaves every blob as it was). Trusted: a Lean that wrote into one of these would corrupt the shared blob, which `get` would then report as corrupt and not place. |
| `BuildCache.get`/`put` (changed) | `get` also reads the machine's cache (its index text is added to the source's; the plan is `get_sound` for any text), checks each blob's SHA-256 before placing it, and places it with `placeBlob`; `put` adds outputs with `putFile`. |
| `beginRefreshStructure`, `refreshMkdir`, `refreshBeforeWrite`, `refreshRemoval`, `recoverRefreshStructure` (`Shell/Store.lean`, C27-R-refresh-structural-io) | Refresh's existing same-base read-only preflight enables this controller for the current process only. Shared list/array action executors use `RefreshStructure.relative`, `mustMove` and the prefix set proved equal to `obsoleteRemoval` by `empty_index`/`remember_eq`; existing planner/action definitions and wire statements are unchanged. Only ordinary component-checked paths under the workspace are adapted. lstat each parent, rename a blocking file/link or whole directory into a fresh `.mochi/conflicts/workspace-structure-*` root before replacement, and report the exact location. Fresh roots prevent overwriting any recovery, including repeated moves of one path; ignored/untracked children and modes survive the directory rename. Late rmtree skips produced paths/ancestors and removals below blocked/missing parents; a removed directory is itself recovered. Pure `relative_safe`, `prepare_compatible`, `displaced_subtree`, `replacement_keeps_subtree`, `erase_keeps_produced` and both `fixture_*` lemmas prove scope, compatible behavior, complete entry recovery and incoming-output preservation in the hierarchical entry model. Existing same-workspace exclusion, faithful observations, atomic same-filesystem rename, fresh destination and syscall/error adequacy remain IO assumptions. No new primitive or trusted file; this does not claim full-command crash atomicity. Checked by `tools/fuzz/structural.py` on loaded, mapped and private hot-daemon routes. |
| `applyModes dir before`, `captureRefreshModes`, `modeParentsBlocked` (C27-R-refresh-local-mode-loss) | The existing trusted mode I/O boundary now executes `Impl/Agent/RefreshModePolicy.plan`, shared by local loaded/mapped refresh and daemon replies. Before any refresh dispatch or store lock, a read-only status against the same workspace base supplies byte-changed/added paths; schema, workspace, base and successful exit are checked, otherwise refresh refuses before writes. Cold local preflight uses refresh's verified text-index producer and exact prepared source, avoiding an unused head flat-table build; `RefreshModeStatus.actions_eq` proves its complete old status reply under the existing load/invariant and table certificates. The walk supplies observed bytes and exe/link/plain kinds. `captureFast_eq` and `finishFast_eq` prove the indexed controller equals the reference policy; `proposed_C3_mode_edit`, `proposed_C3_byte_edit` and `fixture_drop` prove the proposed preservation property, while `untouched_main` selects main's kind. Adoption of this NEW C3 statement is pending Kiran; behavior repair is lead-authorized. The mode file remains the new base's baseline. Old/new baseline paths plus captured edits are processed; a touched path keeps its observed kind, an absent path is restored with observed bytes/kind, and an obstructed path or unrepresentable merged symlink target gets a complete recovery under a fresh `.mochi/conflicts/workspace-modes-*` directory. Ancestors are inspected without following links; links already present are left intact, plain/exe conversion reads the target rather than the referent, and chmod is batched in groups of 200. File/dir observations, status UTF-8/JSON decoding, same-workspace exclusion of concurrent external edits, chmod/ln/readlink and syscall adequacy remain trusted IO, not conclusions of the kernel proof. No new primitive or trusted file. The other four workspace metadata policies are unchanged and remain open on the board. Checked by `refresh_loses_local_modes.sh` and `refresh_preserves_modes.sh` (loaded, mapped and private hot daemon). |
| `walkModes`, `landModeInput` (C27-R-modes-land) | Two existing `find` walks report links and owner-executable files under the workspace. Both prune `.mochi`. Land and resolve abort on a failed walk. The shell also reads the workspace’s existing `.mochi/modes` with the refresh reader. All three inputs use the existing one-path-per-line convention. The client appends `ModeBasis.metadata` in the reserved namespace. Lean proves this leaves the raw proposals and the next modes file unchanged, and proves the previous-mode lookup for each live candidate. The numbered-base planner checks the submitted location and previous mode before emitting a chmod. Correctness still assumes a faithful filesystem walk and workspace metadata. See `tools/modes_land_test.sh` and `tools/remote/perf/stale-land-modes.sh`. |
| `Disk.floorCheck` | Refuses `workspace new` when `freeBytes` is below `MOCHI_DISK_FLOOR` (default 10 GB); an unreadable free space never refuses. |
| `Disk.gc` | Per workspace: runs `mochi workspace status --json` (proved: `statusActs`) as a process; removes a clean workspace unused for the grace period with `mochi workspace rm`; for one with edits unused for `--idle` days removes only `.lake` directories, or (with `--discard-unlanded`) the workspace. Never removes one whose status it cannot read. Use is the newest modification time under it. |
| `Disk.list`, `Disk.status` | Read `.mochi/events.jsonl` (folded by `Workspaces.rows`, pure) or a published `workspaces.json`; sum apparent file sizes. Print only. |
| `NextAction.main`, `readAll`, `parseOpts` (`Shell/NextAction.lean`) | `mochi next`: read standard input up to 16 MiB, print one JSON object, exit with the code in the reply. Opens no file, takes no lock, starts no process. The decisions are `Impl/Agent/NextAction.lean`. The byte reader there is not trusted: its value is used only if the proved encoder prints it back as the input (`accept_sound`). Print only. |

The deploy installer and `tools/site/mochid/memory-max.sh` select the service's
systemd memory ceiling from the target box's `MemTotal` (40%, at least 16 GiB),
before reloading units. This OS configuration remains trusted shell. The default
landing admission is selected after pool sizing in the already listed
`spec/Mochid.lean`; the original `Limits`, admission and head-check definitions
are unchanged. Its configuration equalities are kernel-checked, with no new
assumptions. Memory/unit fixtures and scratch-daemon admission comparisons test
the wiring.

`ErrorRoute.lean` proves the actual path and ENOMEM argument moves and
the open, mmap and native malloc failure jumps into the common decoder.
The gate checks each complete route block and rejects every changed byte
and alternate branch condition. These use the existing decoder and
instruction semantics. Whole error-branch composition remains pending.


## Tree admission (C27-R-tree-dup)

`Mochi/Remote/TreeGate.lean` is kernel-checked policy, not a new trusted
implementation. Before land or resolve enters WAL, the server's existing
planner is wrapped with a check of actual main before and after the complete
batch. A valid main may not become unflattenable. Accepted plans are exactly
the old plans (`guard_eq_old`); `guardB_preserves_tree` connects accepted
batches to `SnapT.after`. Refusals have no batch, events or client writes
(`rejected_has_no_effects`) and take the pre-WAL reply branch (`rejected_wait`).
The existing shell must use this wrapper both at `oneShot` and at `serve`'s
central planner construction, including child/fallback/replan paths. The
existing generation validation still protects the snapshot used for admission.
No new axioms or foreign functions are introduced. Already broken main is
outside this narrow preservation rule; stronger dirty-base repair admission
requires separate review.

Selected batched requests also refuse when no current state can be validated
(`missing_state_has_no_effects`). A future state-free shell must supply a
proved tree-only admission adapter, rather than use an absent state to skip
the policy. Batchless plans and unselected requests retain their old values.


## Array boot and replay (C27-R-boot727)

`Impl/Fast/ReplayB.lean` is a proved substitution: object replay decodes
`ByteArray` payloads with `cobjB` instead of converting them to byte lists.
`replay_eq_CObjB` preserves the entire state, errors and log on every input.
One import in `LoadB.lean` installs it in the array loader; existing definitions
and theorem statements are unchanged.

`Remote/BootArrays.lean` proves the clean-array snapshot and continuation
exactly equal to the existing protocol's clean boot (`bootArrays_eq`,
`fastBootArrays_eq`, `fastBootArrays_follows`). The existing trusted Mochid
shell reads objects and log with its standard array filesystem API while its
store lock is held, reads dirty status with the existing `sys`, and takes this
continuation only for the same valid-frame/dirty-ENOENT condition. Otherwise
it runs `dInitT`, including recovery, unchanged. The lock and faithful reads
remain the existing I/O assumptions; no foreign function or axiom is added.
Boot timing uses elapsed monotonic time including these reads. Tree admission,
pool sizing, request planning and commit validation are unchanged.

### Opt-in mapped daemon (`--footprint`, C27-S4-P0)

`serveFoot` holds the existing store lock throughout its lifetime and uses the
existing WAL recovery interpreter and syscalls before opening any mapping. Its
clean recovered continuation is related to `dNextT` by `ready_fastRec`.
`preparedStore_eq` and `opsPrepared_sound` supply the concrete read bundle and
boot/after/plan obligations. The premises are successful load, `FState.Inv`,
`RdTables.Written`, and `TextIndexWritten` (the mapped file has exactly its
canonical index bytes, with the checked numeric bounds). As in the existing v2
machine, `drunF_drunT2` matches the run until the reference publishes a state
without `Inv`. Full states occur in these proof premises, not in the parent.

`prepareFootprint` and `prepareFootTexts` rebuild private auxiliary tables while
holding that lock. Their writes and mappings are trusted to establish the two
byte-layout certificates, as for the pre-existing change and writer tables.
The text writer keeps one decoded object and its numeric cells at a time.
`checkedTextSpans_sound` does not trust the old span parser: each proposed slice
list is compared with the decoded object's complete text list before its rows
are used. A nonmonotone list or failed check supplies no hint; an owner mismatch
also takes the original text lookup. `mappedTextRd_eq` preserves every lookup.
`textOrderScan_eq` gives exactly the existing index format's sorted header test;
cell and count bounds are checked before mapping. The index covers the immutable
object prefix; P8's per-key/raw-object overlay handles subsequent batches. No new
foreign primitive or axiom is introduced.

`workerFoot` interprets the read machine, using the existing bounded child
transport and `waitStep_const`; publication pins an atomic snapshot/flag-row pair.
The pure planner equalities hold at matching planner inputs, including row data.
Cache provenance, selecting those inputs, queue/admission control, the transport,
and performing OS calls remain trusted shell responsibilities, as in the old
shell. Server actions and replies retain their order; the native checkout keeps
its audit event on the commit lane (`wsNewRd_eq`, `wsDecode_encode`).
HTTP parsing, token admission, deadlines, text rejection and resource caps reuse
the existing functions. A capped plan never enters the WAL. The four integration
checks and the daemon-mode retry check exercise both this path and recovery.

The mapped parent retains metadata, mapped tables and an unforced object thunk.
The separately owned P4 land planner is still incomplete, so land uses the
explicit, capped byte-reload compatibility path in a child. Cold provenance,
some refresh/resolve continuations and specialized legacy GETs likewise keep
explicit bounded compatibility branches. This mode has no resident loaded store
in its parent; it does not promise sub-1-GB memory for those compatibility
children. Bare `mochid serve` selects the original loaded path while mapped
request latency is being improved. `--footprint` or `MOCHID_FOOTPRINT=1` selects
mapped mode; `--no-mapped` overrides either opt-in. `mappedServeOptIn_eq` and
`mappedServeOptIn_default` prove the restored selection policy. The former
`mappedServe` selector and all four of its policy theorems remain unchanged.
This changes shell selection only; engine statements and assumptions are unchanged.
Tables are rebuilt at boot, so no manual prebuild is needed. Required-table
failure stops startup rather than falling back to a resident loaded store.

The head734 admission wrapper uses `guardState_eq`, `planGuarded_sound` and
`opsPreparedGuarded_sound` to preserve TreeGate on the actual pinned state.
The state load stays lazy and runs only inside the capped write child.

The land compatibility branch uses `guardStateLinear_eq` and
`planSharedLand_eq` to share one exact loaded state between planning and repair
admission. `replayLinear_eq` and `loadLinear_eq` preserve the complete replay
result, errors and log while avoiding a copy of the accumulated log at every
record. `opsSharedLandPrepared_sound` has the same load, invariant and mapped
table premises as the previous prepared operations. These are proved core
changes; the loaded state remains local to the bounded child.


### C27-R-tree-dup dirty-base repair admission

`Mochi/Remote/RepairGate.lean` is proved policy, not an additional trusted
entry: for batched land/resolve commands whose encoded workspace-base tree does
not flatten, it scans actual main for self/ancestor coverage and requires the
complete merged post-tree to flatten. `covers_numbered_iff`, `repair_sound`,
`guard_eq_old`, `accepted_dirty_base` and `guardB_accepted_dirty` establish the
check, conditional full-plan identity and published postcondition. Batchless
outcomes stay unchanged. `Foot/RepairGuarded.lean` proves the mapped adapter
against the same policy; its state load stays in the existing bounded planner.
The existing generation recheck runs this planner again on current main before
commit. Existing store/DAG and pinned-read invariants are unchanged.

The already-trusted `Mochid.lean` shell additionally counts **answered**
main-moved repair refusals by workspace in an in-memory reference, on the serial
commit lane. A second or later refusal appends its count and says to refresh to
head and retry; a successful batched land or resolve for that workspace clears it.
Speculative attempts do not count. This is diagnostic only: it does not change
admission, scheduling, priority, batches, WAL calls, server events or client
actions. `repeatNote_no_actions` proves annotated failures remain failures. The
counter lasts for a daemon session (loaded and mapped modes); one-shot service
has no cross-process counter. It adds no persistent state and resets on restart.


The refusal count survives a refresh that joins multiple heads, and claims/releases. The two-head HTTP regression first reproduced a lost count, then passed with the count retained after refresh and another movement of main. Only a successful batched land/resolve resets it.

The mapped speed adapter retains grouped numeric operation IDs, tree edits,
change metadata and packed operation rows for the initial immutable prefix.
`preparedCompact_eq` identifies these reads with the original mapped constructor
under its existing successful-load, store-invariant and canonical-table premises.
Unsupported packed values and appended entries use the pinned current reader;
`packedOp_eq`, `packedStamp_eq` and `KeyCache.valid_extend` certify that policy.
The numeric checkout table is `TabI.build` over reads (`buildFlatTab_eq`), remains
correct on extension (`flatPrefix_extend`), and has no retained line texts.

Fresh landings may use the existing virtual submit/land and retry certificates,
with exact cached metadata and reply equalities. `planMemoKeys_sound` and
`opsNativePrepared_sound` relate the adapter to the unchanged daemon planner and
repair admission. Ambiguous retries, present object hashes, dirty bases and other
unsupported cases retain the bounded compatibility path. `FState.loadHash_eq`
identifies its indexed loader with the old loader on all inputs, including errors.
Graph memoization exists only in one bounded planning attempt; `memoHeads_eq`
is unconditional and `requestStore_eq` uses the existing invariant/agreement.
The shell keeps prefix caches paired with their initial constructor and successful
extensions, as certified by the preceding theorems. This adds no foreign primitive,
axiom, file-format assumption or change to WAL/publication semantics. Loaded remains
the default until the separately recorded speed and memory rollout gate passes.

The virtual landing overlay shares the new write-key set, grouped op map and
root snapshot as values before constructing per-key readers. The unconditional
equalities `newOpMapGrouped_eq`, `writersAfterCached_eq` and `afterLandShared_eq`
preserve original key order, duplicate-id override order and every root/file
read, including malformed inputs. This is pure allocation and evaluation-order
optimization; it introduces no additional trusted assumption.

`noTreeReplyRd_eq` identifies the mapped forge HTTP root guard with the loaded
`Flat.noTreeReply` under the existing reader agreement. Both shells reject the
same tree-dependent forge queries when main has no flattening.

`checkedSharedKeys_eq` is an unconditional equality to the existing native
landing certificate path. It constructs one snapshot object and virtual result
and reuses them in the unchanged action, append and retry checks; it does not
remove a check or add a trusted assumption.

C31-G7 restart caches propose locator/index rows and text-index bytes from
`.mochi/footprint`. Lengths, prefix/payload hashes and checksum-framed metadata
reject obvious stale, truncated, corrupt or incomplete proposals early; they
do **not** establish semantic canonicality or prove the conditional memo
lemmas' healthy/canonical-prefix premises. `locatedFrames_eq` constructs the
canonical locator once; `bootScanLocated_eq` shares those freshly computed hashes
with the mandatory collision-checking store scan. `locatedIndex_eq` identifies
the resulting pair with the original `locsIx`, so comparing a saved proposal
needs no second SHA pass over the objects. On a text-cache hit,
`verifyTextBytes_sound` checks exact numeric chunks in place, one object's numeric rows
at a time, and certifies the entire original `encIx (textSpanRows D)` plus the
recomputed count/sorted/prev state. A hit never constructs or writes a complete
replacement text table. `checkedTextBytes_eq` proves unconditional selection of
the original bytes. A mismatch runs the original bounded-memory streaming
builder and replaces the auxiliary cache; no unvalidated proposal reaches the
mapped reader. A failed text build returns no text table and uses the original
reader fallback. Store errors still have exactly the existing `bootScan` behavior.
No checksum collision, prefix identity or cache-provenance premise is added.

`checkedTextSpansDirect_eq` and its compiler equality remove the redundant
full-object decode and temporary text-payload copies during that validation.
`spanNB_values`, `cobj_texts_head` and `decodeTextSpans_values` relate the numeric
span parser to the existing object decoder, including its final byte offset.
`decodeTextSpans_rows` relates those same positions to the original R2 parser;
its proved bounds identify relative payload slices with absolute object-file
slices. Thus every malformed input and noncanonical encoding preserves the old
accept/reject and exact row values. This is an unconditional equality, not a
premise that a stamp or hash claims to discharge. The old definition and
statements remain unchanged; no new trusted primitive is used.

`checkedMemo_eq`, `checkedLocsIx_eq` and `checkedTextIndex_eq` make selection
unconditionally equal to the original builders; `checkedMemo_hit` proves an
accepted proposal is exactly canonical. None assumes store health, cache
provenance, prefix identity, or collision freedom. `locsIxMemo_eq` and
`textIndexMemo_eq` remain unchanged conditional optimization lemmas, rather than
an unchecked boot certificate. The text stream's faithful filesystem writes
and reads remain the original I/O-shell obligation. Its row and count bounds
are checked as in the original builder. Warm boots still perform the mandatory
store scan and exact row verification; the duplicate object hashing and the
replacement text-table build are removed. The earlier unchecked memo-only
speed measurements remain withdrawn.

`prefixFold_eq` and `logHashPrefix_eq` preserve the old prefix hash while
folding without copying the object prefix. Atomic publication, store locking,
the pre-existing writer-table `FootStamp`/`FlagsKept` contracts, mode selection,
`RdTables.Written`, `TextIndexWritten`, existing specs and theorem statements
remain unchanged. No new trusted file, FFI entry or logical axiom is introduced.

The mapped parent uses `Foot/RunColumns.lean` to check arithmetic runs in
1024-slot operation-column blocks. A failed check keeps the exact dense block.
`RunColumn.read_pack`, `compactRunData_eq`, and `preparedRunData_eq` prove
all indexed reads and the complete prepared reader equal the previous ones,
for arbitrary arrays and tables. The text and raw-object closures retain only
the fields they read (`mappedTextFields_eq`, `rawObjectFields_eq`), releasing
construction-only boot metadata. There is no new trusted function or premise.

`Foot/FlatBootKeys.lean` replays historical snapshots from the existing compact
key cache when the publication builds or advances its line-ID table.
`advanceFlatKeys_eq` identifies the result with the existing `advanceFlatRd`
under the same successful load, state invariant, reader agreement and key-cache
validity used by the existing snapshot reader. No saved proposal is trusted.
`headIsOf_none` records that a nonempty nonlinear history keeps `headIs=none`;
that field is a semantic linear-history certificate, not an auxiliary index.
`Foot/GroupedOps.lean` groups an import's line operations once instead of
filtering all edits once per file. `lineKeysGrouped_eq` and `objOpsGrouped_eq`
preserve the complete ordered output on every input, including repeated IDs.
Its compiler equality is imported before PackedColumns is compiled. Existing
definitions and statements are unchanged, with no new axiom or trusted entry.
The cold writer-table fold uses `writerStepGrouped_eq` to preserve the existing
`Disk.stepG` (also identified by `footprintWriterStep_eq`). Set-based key
deduplication includes the tree key and preserves the original order exactly.
`writersTabsShared_eq` preserves all four canonical writer tables while
sharing the bucket array across bucket lookups; it needs no validity premise.


### C27-T-read-after-land: publish before acknowledgement

The loaded worker now calls `publishPub` before resolving the landing's
answer promise. Previously it resolved the promise before `stepTab` and
`rowsFor`; reads pinning `d.pub` during that work could see the preceding
generation after a successful landing. Batchless deliveries retain their
already-current bundle and generation. The mapped worker already publishes
before answering. WAL calls, durable acknowledgements, plans and response
bytes are unchanged.

`Remote.ReadAfterLand.read_after_commit` identifies the following read's
advanced generation in the existing serial specification,
`deliver_after_commit` identifies the old machine's delivered snapshot, and
`cli_after_commit_eq` retains the reference renderer on that snapshot.
These use only the standard axioms. Actual `IO.Ref` publication followed by
`IO.Promise.resolve` remains trusted shell sequencing, exercised by
`tools/remote/read_after_land_test.py`: a FIFO blocks the existing flags-cache
write, so an early acknowledgement fails deterministically on the old binary.
The test releases the writer and checks immediate reads without retries.

### Disk resolve admission reader sharing (C27-R-resolve-disk)

`Foot/ResolveAdmission.lean` keeps the existing request-local historical reader
through resolve's post-plan tree admission. `planResolveSharedAdmission_eq`
and `planResolveSharedAdmission_sound` preserve the complete original planner,
including its dirty-base/error fallback, under the unchanged pinned-load,
`Inv`, reader, key-cache and flat-prefix contracts. Only standard axioms are
used. No new trusted entry, certificate or filesystem premise is introduced.
`Foot/ResolveRoots.lean` memoizes the root beside existing file graphs and
shares tree-operation records only after checking complete value equality,
including raw operation and ordered past. `shareOp_eq`, `shareRoot_eq`,
`memoRoot_eq` and `memoSnapshotRoot_eq` hold for arbitrary inputs, including
mismatched records under one id. `resolveSharedRootStore_eq` uses the original
load/invariant/reader/cache contracts. There is no persisted cache or new
head-is-snapshot assumption.
`Mochid profile-resolve`, `profile-resolve-roots` and `profile-resolve-admission` are opt-in local
diagnostics; they force their results before reading monotonic clocks and do
not commit batches. The native `resolveprofile check` compares complete old
and new plans on valid, stale, conflicted, invalid and retry fixtures.

### Native text byte refinement

The captured 447-byte `put_text` has 109 checked instruction boundaries.
`TextCpu` extends the existing engines with the register BT, byte SHR and
32-bit OR forms used by this function. The BT model copies RDI bit 62 to
CF, retains ZF and permits every value of the other arithmetic flags.
The existing instruction engines retain their preceding execution proofs.

The original packed raw-cell path reaches its actual slice tail call in
21 instructions, restores the caller saves and supplies arguments equal
to the unchanged `R2.Read.putText` action. Within the conversion loop,
the original byte load and signed-byte branch select the five-instruction
ASCII path or the extended-byte path. Every byte completes this encoding
block within 13 instructions and establishes one unchanged `latin1` fold
step, represented output bytes, the exact physical count and protected
RAM. Register/vector frames and advisory-world completion, finite-prefix
safety and result witnesses are proved. The source, stack, code, count and
destination ownership/separation premises remain explicit. The encoding
block admits an initial represented count through 65534.

The additional 60 modules contribute 581 standard-axiom reports. The reader
gate requires 3652 library reports and 340 whole-ELF reports. It checks every
text instruction against objdump, rejects 274 branch alternatives, 109
instruction replacements, four BT operand changes and ten changed ELFs.
Header comparison covers the prior 268 ELF theorem statements. A finite
`Fin 256` kernel decision proves the leading-word identity.

Captures are local. Full-function text loop composition, inline writes and
advice, escaped-cell dispatch, caller return, full reader commands, opaque
FFI adequacy, deployed-image confirmation, inflate and Darwin remain pending.
Both C components are in the TCB. Hardware/System V fidelity and the
memory/OS premises documented above remain assumptions.

The register BT model follows the Intel instruction semantics for the
selected bit and flags. Its fidelity to the processor joins the existing
hardware/ABI model boundary. [Intel SDM, BT](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=241)

## Native text capacity and inline flush

The original five-instruction capacity check selects the encoding body at pending
sizes through 65,534 and the inline flush at sizes 65,535 and 65,536. A non-flushing
iteration refines one unchanged Latin decoder step within 21 instructions, retaining
the represented bytes, physical count, source/end-pointer condition and owned RAM.
The four-instruction epilogue restores RBX and RBP and returns through the stored
caller address.

The original inline flush handles every represented positive pending size through
65,536 and every admitted write reply. Positive partial writes decrease the native
remaining count and emit the exact corresponding prefix. A complete write reaches
the real encoding body with RDX zero and RCX one. RAM retains its original contents
through the flush, and the following byte insertion publishes the physical count.
Zero and errno replies execute the original status-three exit path after the exact
emitted stdout prefix. Stderr retains its initial contents. Completion, finite-prefix
safety and inhabited final witnesses hold for the loaded ELF bytes.

The addition supplies 18 modules, 44 standard-axiom reports and three loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF reports.
All 281 preceding ELF declarations are retained verbatim. Source/pending readability,
ordinary writable output slots, ownership/separation, finite admitted kernel replies
and hardware/System V/Linux fidelity are explicit premises. The complete streaming
loop, entry and advisory path, escaped-span dispatch and caller composition remain
pending. The captures are local, and both C components remain in the TCB.

The mapped parent retains reply payloads as byte arrays through
`Remote/PlanReplyB.lean`, `PlanReplyBWire.lean`, and `DaemonReplyB.lean`.
`decode_eq` and `decode_encoded` identify the unchanged child packet with the
original Plan; `next_eq` expands every new machine action/state to `dNextF`
exactly, including WAL calls, acknowledgements, pending plans and delivery.
`render_eq` preserves the complete HTTP bytes. The unchanged repair hook sees
only batch presence and refusal text; `moved_shadow_eq`, `restore_self` and
`restore_repeat` preserve that decision and every resulting note. Its large
reply payloads are never expanded in the parent. Fork/pipe fidelity and the
existing shell's filesystem effects remain the same trusted boundaries.

`Shell/FlatBootStamp.lean` retains the checked boot prefix's size/hash and folds
only appended bytes when publishing a flat cache. `append_eq`, `snapshot_eq`,
`write_eq` and `publish_snapshot_eq` preserve the original complete stamp and
writes. `covers_eq` checks cached prefixes without an extraction copy;
`readFor_eq`, `prepared_main` and `start_eq` allow the same cache read before
pure reader construction, releasing the checked objects array sooner. The
immutable mapped prefix is the existing boot contract; no hash injectivity,
new external function, axiom or trusted file is added.

`Foot/FlatBootWarm.lean` fills only absent compact metadata with the reader's
exact fallback, retaining existing positive entries on every input.
`fill_reads`, `saved_congr` and `advanceFilled_eq` prove the complete cache
producer unchanged without additional hypotheses. `FlatBootPacket.decode_encode`
transports those complete rows through the existing capped fork, keeping replay
graphs in the child; a failed transport takes the original producer. The parent
writes the same payload and stamp. No new external primitive is introduced.

A publication also pins its complete saved rows with the same reader.
`Foot/SavedBasis.basis_eq` identifies a status basis read from those paths and
line IDs with `basisTab`, under its existing reader/invariant/table contracts
and the canonical saved-row provenance already required by `FlatBoot.table_ok`.
Empty row sets retain the old basis so an invalid tree cannot become an empty
workspace; negative file rows remain failures. `publishedFlat_ignores_bootstrap`
shows that a pinned publication ignores the initial fallback table. Accept
already waits for that publication, so the runtime releases the obsolete boot
root instead of retaining it after every later landing.

### C27-S4 parent publication finite appended lookups

`Mochi.Foot.AfterLookup` precomputes a new change's finite op map, write-key membership set and ordered write list outside per-file callbacks. `submitted_eq`, `after_eq` and `ops_eq_native` equate them unconditionally with the original arbitrary-batch reader and machine operations, including duplicate IDs and error branches. The existing definitions and statements are unchanged; only standard Lean axioms are used. This adds no native primitive or trust boundary.

## Complete native Latin streaming body and caller return

The original code from `put_text+216` processes a nonempty represented source
through every capacity branch, byte encoding, pointer test and inline flush,
then executes the original stack release, saved-register pops and caller return.
Every pending size from zero through 65,536 is covered. The proof includes
repeated flushes and every positive partial, zero and errno write reply.

On success, emitted stdout plus represented pending bytes equals the initial
logical output followed by the unchanged `R2.Read.latin1` decoder. Stderr retains
its initial contents. The native return restores the saved RBX and RBP words,
advances scratch RSP by 40 bytes, preserves the other callee-saved registers and
vectors, and retains the selected caller RAM. Status-three termination has an
exact stdout prefix of the same expected decoder output. Loaded-ELF completion,
finite-prefix safety and inhabited final witnesses are proved.

The addition supplies 16 modules, 45 standard-axiom reports and three loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. All 284 preceding ELF declarations are retained verbatim. The source
size is below 2^64. Source, code and save-word ownership/readability, ordinary
writable output/count slots, the stored caller return address, finite admitted
kernel replies and hardware/System V/Linux fidelity are explicit premises.
Function entry and cache advice, escaped-span dispatch, the empty-source bypass,
full commands, opaque FFI adequacy, deployed capture, inflate and Darwin remain
pending. Captures remain local, and both C components remain in the TCB.

## Complete native admitted Latin spans

The original admitted Latin path from `put_text+62` now runs both source bounds,
the touched-byte counter update, either threshold branch, the entire opened-table
cache-advice loop, source setup, the empty-input bypass or full streaming body,
and the actual caller POP/RET. Every represented pending size through 65,536,
byte encoding, repeated flush and partial, zero or errno write reply is covered.
Success output plus represented pending bytes equals the initial logical prefix
followed by the unchanged `R2.Read.latin1` decoder. Status-three failures emit an
exact expected-output prefix. Saved registers, vectors and selected caller RAM
are framed. The touched counter finishes at most 262,143.

The advice proof uses the existing physical opened-table representation at its
exact shared global addresses. Empty tables and every represented descriptor
are covered, including all admitted madvise successes and errors. Each rejected
source bound reaches the actual damaged-table call and agrees with the old
guarded text action. Completion, finite-prefix safety and inhabited final
witnesses are proved for the admitted path, including its empty-source return.

The addition supplies 41 modules, 95 standard-axiom reports and six loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. All 287 preceding ELF declarations are retained verbatim. Premises give
the exact readable represented source length, non-wrapping source extent,
ordinary writable represented buffer/count/stack slots, selected byte ownership
and separation, at most 24 readable mapping descriptors, stored caller saves
and return, finite hardware-admitted kernel replies and hardware/System V/Linux
fidelity. Both code premises in the loaded whole-span contracts derive from the
ELF image. Packed and escaped entry, malformed-span diagnostic composition,
full commands, opaque FFI adequacy, deployed capture, inflate and Darwin remain
pending. Captures remain local, and both C components remain in the TCB.

### C27-S4 parent tail replies and historical bases

`Mochi.Remote.PullRanges` describes the original pull response as fixed-size mapped ranges. `parts_eq` and `reply_eq` prove every concatenated byte, including the HTTP length, protocol version, object suffix and log suffix; `check_eq` and `answer_false` preserve prefix admission and its refusal. Only a Boolean crosses the existing bounded fork. The sender then uses the existing TCP send operation on one range at a time. Its mapping is the ready snapshot's existing immutable base (`objects_get`); extending that snapshot preserves the base (`extend_base`, `snapshot_bytes`). The original held-store-lock and immutable-prefix contracts of Mmap and ordered TCP sends remain the shell boundary. No C shim, foreign declaration or new axiom is added.

`Mochi.Foot.BasisPacket` moves a cold historical basis producer into that same fork. It encodes exact path references relative to any dictionary already held by the parent. `decodeRefs_encodeRefs` and `produceRefs_eq`/`produceAnyRefs_eq` use the unconditional `StatusRefs.unpack_pack` identity; no canonicality, uniqueness or hash assumption is made about the compression dictionary. `produceRefs_readerAt_eq` and `produceAnyRefs_readerAt_eq` preserve the original producer under the existing loaded-store invariant, reader agreement and valid key cache. Boot-prefix history uses compact snapshots; the known boot head and appended snapshots retain their original framed reader. Parent cache guards, updates and size limits are unchanged, and transport failure takes the original producer.

## Complete native admitted Latin text entries

Both admitted Latin entries now run from the original `put_text` entry through
the actual caller return. The packed path establishes the original bit fields
and scratch stores. The escaped path executes its actual E8, the complete
47-instruction span callee, its returned words and the encoding branch. Its
59-instruction entry and decoder composition also covers the raw encoding
selection. Both Latin paths then execute the source bounds, touched counter,
complete opened-table advice, empty-input return or complete streaming body,
and original POP/RET. Every pending size through 65,536, encoding and capacity
branch, repeated flush and partial, zero or errno reply is covered. Success
output plus represented pending equals the initial logical prefix followed by
the unchanged `R2.Read.latin1` result. Status-three failures emit an exact
expected-output prefix. The original caller stack advances by eight, with
actual saved RBX/RBP, the other callee saves, vectors and selected RAM framed.

The native packed and escaped spans agree with the unchanged `spanAt` action.
Explicit represented-object size and extracted-byte equality make the existing
`putText` action equal `put (latin1 bytes)`. Escaped heap resources are stated
before the callee writes its two actual scratch results. Its native memory
frame transfers the source, globals, pending bytes, writable slots and opened
descriptors. Actual prologue and CALL stores establish and retain both saved
registers and the incoming return word. The body owner protects the epilogue
words and restricts to the original retained bytes on return. Arbitrary native
flag outcomes are covered. Completion, every finite-prefix safety and inhabited
final witnesses are proved.

The addition supplies 35 modules, 81 standard-axiom reports and ten loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. Every preceding 293 ELF declaration is retained verbatim. The text,
span and word-helper code premises derive from the same checked ELF loads,
including their linked symbol placements and relative native call targets.
Premises retain readable represented source and non-wrapping extent, ordinary
writable buffer/count/scratch slots, selected ownership and separation, the
shared mapping representation with at most 24 descriptors, valid admitted
escaped rows, the actual incoming return word and finite hardware-admitted
kernel replies. Hardware, System V and Linux fidelity remain assumptions.
Complete commands,
opaque FFI adequacy, deployed capture, inflate and Darwin remain pending.
Captures remain local, and both C components remain in the TCB.

## Complete native admitted raw text entries

The original packed and escaped raw `put_text` entries now compose through
all admitted slice strategies and the actual caller return. Empty input
preserves every represented pending byte. Positive lengths use buffered,
direct or repeated-chunk output, with all pending sizes through 65,536,
complete opened-table maintenance and every finite admitted partial, zero
or errno reply. The escaped path executes its actual CALL, full span callee,
returned-word loads, encoding branch and seven-instruction restored tail
transfer. Its two actual decoded output words and saved RBX/RBP words provide
the four writable slice save slots. Selected heap frames transfer the initial
object, counter, count, pending bytes and owned descriptor reads through the
span and the four real slice PUSH stores.

Successful output plus represented pending equals the unchanged `R2.Read.putText`
action on the initial logical output prefix. The touched counter is bounded
through 262,143, the original caller stack advances by eight, and callee saves,
vectors and selected RAM are framed. Status-three failures emit an exact prefix
of the pending bytes followed by the selected old object slice, with stderr
retained. Completion, every finite-prefix safety and inhabited final witnesses
are proved for every admitted path. The existing spec definitions and theorem
statements retain their meanings.

The addition supplies 22 modules, 56 standard-axiom reports and 21 loaded-ELF
contracts. The reader gate requires 3,652 library reports and 340 reader ELF
reports. All preceding 303 complete ELF theorem declarations are retained.
The initial text, span and word-helper code premises derive from checked ELF
loads, symbol placements and native relative targets. Source and object
representation, readable mapped bytes, nonwrapping source bounds, writable
stack and buffer words, ownership and separation, valid escaped rows, the
actual incoming return word, at most 24 represented mappings and finite
hardware-admitted replies remain explicit. Hardware, System V, Linux and
machine-model fidelity remain assumptions.

Complete command boundaries, opaque FFI adequacy,
deployed capture, inflate and Darwin remain pending. Captures remain local,
and both C components remain in the TCB.

### C27-S4 flat-prefix row references

`Mochi.Foot.FlatPacketRefs` replaces the complete flat-prefix child packet at the daemon call site with exact references to the pinned previous rows. `unpack_pack_one`, `unpack_pack`, `decode_encode` and `produce_eq` are unconditional identities: complete payload equality admits a reference, and decoding restores the old producer value, including paths, negative rows, duplicates and order. Unchanged line-ID lists retain their existing parent objects across publications. The dictionary is the same immutable value in the fork and its receiver; transport errors keep the original fallback, caps and cache-write policy. No new FFI, unsafe code, hash premise or axiom is added.

### C27-S4 compact key metadata in the parent

`Mochi.Foot.PackedKeys` stores line-ID lists as exact consecutive ranges, with an unconditional expansion round trip for every list, including gaps, duplicates and arbitrary order. `decode_encode` preserves the complete per-change metadata and the original TreeMap shape. `cache_lookup` and `read_cells` preserve every positive, negative and fallback lookup; `cache_valid` preserves the existing key-cache validity premise. `head_eq` and `prepare_store_eq` identify the complete new prepared reader with the old one for arbitrary input tables and key caches, without a loaded-store premise. Parent tree reads use metadata alone and line reads expand only the selected path. The full key-cache interface is a standard memoized thunk used within the existing bounded child; `ofPacked` holds only compressed data. The boot scan uses its original full cache temporarily for the existing flat-cache finish, and an IORef forces compression before constructing reader callbacks. No C changes, new foreign declarations, unsafe implementation or axioms are added. Fork isolation, immutable mappings, the store lock, standard runtime thunk adequacy and ordered TCP sends remain the existing shell boundary.

The subsequent local consumer uses existing P5/P2 producers without adding
trust: `LocalRRPair.prepare_eq` is unconditional equality to shared preparation,
with only requested roots retained. `fileReader_eq` uses the existing exact
source, invariant, load and key-cache certificates for bounded file joins;
the compact tree reader is still observational. `LocalRefreshPair.material_eq`
and `tables_exact` derive paired line-ID observations, and `prepared_cold_eq`
returns the original entire cold client plan under its unchanged collision,
load, invariant, written-table/text-index and known-origin Twin contracts.
The selected-item consumer filters irrelevant document reconstruction using
`LocalResolveSparse.items_eq` and `callback_eq`, both unconditional; named-ID
and write-key sets are prepared once as data. `ColdRowsAnc.rows_eq` reuses
exact source ancestry after the existing store-order gate, falling back to
the old row constructor otherwise. Unchanged refresh
versions skip changed-path comparisons by `changed_version_eq`. Command read
preprocessing uses `FlagReadsSparse.command_eq`. Existing theorem statements
and spec definitions are retained. Resource claims come from native runs.

`LocalResolveSparse.dropped_eq` preserves the complete requested projection
of the original dropped-file list, including its order. Its metadata thunk
is forced only for requested inodes already known to be gone.
`staleLazy_eq`/`landingLazy_eq` avoid building write-set metadata when a
selected change has no reads; the whole item/callback equations are
unconditional. `LocalResolveReply.touches_eq` checks the same live line IDs
using the existing byte-array view. `reads_eq` and `landCertified_eq` preserve
the complete old declaration result, reply and append certificate for every
reader and callback; there is no new state or cache-validity assumption.

`SelectedColdRows.cold_sound` returns exactly the canonical flag table's
requested landing rows, with canonical global `TabOK` derived separately
from the existing invariant and checked main order. Partial rows are never
claimed globally sound. `LocalResolveProjection.acts_eq` proves they preserve
the complete resolve action stream, including candidate-row append behavior.
`LocalRRSelected.prepared_cold_eq` identifies the new whole local plan with
the original cold client plan under the unchanged collision, load, invariant,
written-table, text-index and conditional known-origin `Twin` contracts.
Declined selected construction or admission uses the original lazy fallback.
Refresh retains the proved paired-file consumer. The native gate confirms
only `propext`, `Classical.choice`, and `Quot.sound`; no existing theorem
statement, spec definition, trusted function or axiom is changed.

## Complete native escaped and Latin source diagnostics

The original escaped text entry now covers valid returns and every short-table,
malformed-count and invalid-row diagnostic. The packed and escaped Latin and raw entries
also compose through both object-source rejection guards and the complete fixed
native diagnostic. Every rejected span or source bound selects the unchanged
`R2.Read.putText` damaged-table error on the initial logical output. Native
I/O completion and failure follow `ErrorDamagedResult`, including failures
while flushing stdout or writing stderr. Completed diagnostic output has
status four, the exact damaged-table message and its newline. The proof
includes completion, safety of every finite prefix and an inhabited native
exit result.

All diagnostic CPU blocks, stdout flushing, stderr writes and exits execute in
the shared Linux and advisory process model. Requested write bounds are derived
from the actual native loop resources. Every finite admitted partial, zero and
errno reply is covered. The escaped source-rejection proof tracks the actual
helper CALL slot overwritten by the three word reads. Its current writability
is derived from those stores and carried through the returned-word dispatch.
Stable diagnostic bytes and the remaining stack words transfer through the
span memory frame.

The addition supplies 63 modules, 134 standard-axiom reports and sixteen loaded-ELF
contracts. The reader gate requires 3,652 library reports and 340 reader ELF
reports. All preceding 324 complete ELF declarations are retained. Initial
text, span and word-helper code derives from checked ELF loads and placements.
The source-bound theorems relate the represented old decoded span to the actual
native words before either rejecting comparison. The raw paths execute the
restored tail transfer, all four slice saves and the real diagnostic CALL.
Their five writable stack slots are derived from the saved words, both decoded
words and the actual incoming span return word. The shared diagnostic entry
has the same native stack depth for Latin and raw source rejection. The loaded
raw contracts also derive initial slice code from the checked ELF text segment.

Mapped representation, readable bytes, writable stack and buffer words,
ownership and separation, fitting fixed diagnostics, bounded pending output,
valid rows for source-bound rejection and finite hardware-admitted replies
remain explicit. Hardware, System V, Linux and machine-model fidelity remain
assumptions. Complete commands, opaque
FFI adequacy, deployed capture, inflate and Darwin remain pending. Captures
remain local, and both C components remain in the TCB.

C31-R-checkout-job-caps routes full mapped agent status through the existing
`statusBasisInFoot` cache and `StatusBasis.plan`, like compact status. The new
`FullStatusBasis.plan_eq` identifies its complete plan with `planBoundedForge`;
`FullStatusBasis.attempt_eq` covers the `MappedRefreshQueries.plan` actually
used for full land-class agent protocol requests. Both hold
under the existing snapshot relation/invariant, flat-table agreement, landed
numbered base and exact canonical-basis premises. A missing canonical basis
keeps the old router (including conflicted bases). The shell cache retains its
existing immutable-history agreement responsibility; no trusted primitive,
axiom, cap or existing theorem/spec statement changes. `Main.statusText` uses
the existing compact transport with its existing full-request fallback.

The same item bounds mapped status/basis/diff-basis reconstruction and reply
rendering with the existing read fork and one monotonic read deadline,
including pool admission. Child refusal, fork failure or invalid packet never
starts a second unbounded reconstruction in the parent. Cache decoding and the
existing bounded immutable cache update remain shell IO. The new
`FullStatusBasis.basis_packet_eq` and `diff_packet_eq` identify successful
packets with the old parent fallback values, using the existing load/invariant,
reader agreement and key-cache validity premises. No new FFI is added.
Loaded forge/CLI/status reads and explicit `--plan-in-process` mapped reads
retain their parent safety watchdog; its record now retains the original
request id, kind and workspace for hard-cap exits. Linux fork cancellation,
process isolation, monotonic-clock and socket adequacy remain trusted IO.
`tools/remote/read_cap_test.py` stops only its own scratch basis child: the
old binary exits75, the repaired binary refuses just the read and answers the
next request with unchanged store bytes. It also checks request attribution
on an intentional in-process parent-watchdog exit. The mandatory regression
runner includes this test through `mapped_read_cap.sh`.

`Foot/ForkFlags.cold_eq` identifies the sequential fork entry with the
existing `ColdKeysTasks.cold` flags checker unconditionally. Only the
`rebuildRowsFoot` callback selects it; no recovery/cache policy or C primitive
changes. Regular task-pool workers are not inherited by a raw fork, so a
callback must not wait for such workers. The existing incremental-import
regression stalled in the old callback after a5ms plan; the same ten tests
pass in10.174s with the sequential entry. Thread/runtime and fork adequacy
remain trusted IO; the optional flags table itself is kernel proved equal.


### Mapped flags recovery after readiness

`Foot/ColdWriterCache.prepare_eq` identifies the recovery reader with the original mapped reader under its existing `Rd.Agrees` and `KeyCache.Valid` premises. The recovery child builds ordered writer lists once from compact metadata. This removes repeated decoding of the mapped writer-index delta during historical stale-read checks. `RecoverRows.extend_sound` and `recover_sound` give the existing complete `TabOK` contract from the existing loaded-state invariant, reader agreement and key-cache validity. A saved seed additionally carries equality to the canonical flags table for its covered prefix. Persisted cache provenance and log-prefix stamp validation retain their shell responsibilities.

The first mapped publication accepts the existing exact-cache and single-row cases. Other recovery begins after the listening socket and ready message. Its pure computation uses the existing bounded planning pool and child transport. A missing table uses the existing planner fallback while warmup runs. Each publication receives a fresh generation from the existing monotonic counter. `rowsAtFoot_same`, `rowsAtFoot_other` and `rowsAtFoot_snapshot` check the conditional row installation and snapshot preservation. The shell atomically installs matching-generation rows, serializes flags-file writes with the existing rows mutex and preserves a newer persisted prefix. Atomic references, the mutex, counter operations, immutable mapped inputs, process isolation and filesystem/socket execution remain shell and runtime assumptions.

`tools/remote/boot_flags_test.py` stops its own scratch recovery child and checks that readiness and the checked-merge capability endpoint remain available. It also lands a newer change while that child is stopped, then checks that the obsolete warmup leaves the newer publication and saved flags intact. The flags bytes are compared with a full loaded reference on a separate scratch copy.

### Client diagnostics
The CLI samples its own peak resident memory via `mochi_cli_peak_mb`
(getrusage) and starts a best-effort HTTPS POST after releasing the lock.
The diagnostic has no role in the store protocol. See tools/health/telemetry/README.md.

### Coordination

The pure code in `Mochi/Coord` handles conflict expansion, fencing, admission,
receipt selection and reconciliation. The shell in `Mochi/Shell/CoordIO.lean`,
`Main.lean` and `Mochid.lean` supplies the current snapshot, server clock,
audit events and workspace token. It relies on the existing store lock,
serialized writer, process transport, durable file sync and atomic rename.
The lease table lives in `.mochi/conflict-claims`. A malformed table fails
closed. Its generation survives an empty table. Preserve it across restart.
Workspace token files are recoverable by claiming again. The table is
separate from the landing journal. A committed resolution retires the
corresponding claim using main order and resolution evidence. Expiry
handles abandoned leases. No new native primitive or axiom is required.

The proofs assume a consistent writer view and faithful execution of the
shell actions. Event provenance and server time are runtime inputs.
Generation numbers are public. The protocol assumes cooperative workspace
identities within the existing authorization boundary. Review incomplete
evidence before relying on a replay. See [coordination](conflict-coordination.md).
