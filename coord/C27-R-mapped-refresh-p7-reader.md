# P7: past-safe directory queries for mapped refresh

Status: implementation complete; source1799 proofs, comparisons and all22 final checks passed.

P7 owns this outer query wrapper. P6b owns retreatTab, the non-chain
generalization and once-per-view tree indexing. P3 retains flags/boot; P5's
parent text-residency proposal remains a separate decision. The initial split
was published in1774, P6b agreed in1782, and the revised scope is recorded on
C27-R-mapped-refresh-p7-cache. P5's1786 preserves the original RefreshFlat
interfaces and exposes P6b's optimized implementation as RefreshRetreat.

## Cause and implementation

AttemptMemo.reader eagerly memoizes the canonical head before invoking its
callback. Raw treeExp constructs cumulative predecessor lists for historical
tree operations. A wrapper inside that callback cannot avoid constructing
these lists. The earlier exact-snapshot wrapper proved equal and passed small
tests but still exceeded the default private-child memory cap on the large
copy; it was removed without landing. Earlier path-cache work was also
restored byte-exact and is not included.

MappedRefreshQueries.plan runs before AttemptMemo, retaining the canonical
source separately from TreeQueryReader's existing past-safe observational
reader. LocalRRPair.files shares bounded per-file history; LocalQueryRR.reuse
shares requested compact roots; LandTextCache uses P5's existing streaming
text producer. The published/retreated/fallback file tables retain P6b's
RefreshRetreat.baseTabOf selection. Canonical source admission is unchanged.
Other commands and error cases use the exact previous computation.

plan_eq preserves the entire previous guarded plan, including replies,
filesystem actions and server batches. run_loaded relates the same plan to
the loaded machine. flat_queries, exact_queries, retreat_queries,
retreatTab_queries, table_exact and tables_exact transfer only the relevant
observations. prepare_eq justifies the per-file/root/text sharing. Shortened
tree records are not claimed to satisfy Rd.Agrees.

Premises are the existing successful load, invariant, canonical StoreRd
agreement, KeyCache.Valid and TabIFor certificates. All audited theorems use
only propext, Classical.choice and Quot.sound. Existing theorem statements
and spec definitions are unchanged; no trusted entry or axiom is added.

## Measurement and checks

The frozen1745 copy contains3833 files and1859642 line texts, with objects/log
hashes matching P6b's published seed. The non-chain historical case starts at
1740 with a nonempty README edit and read marker. Measurements use private
loopback copies and locally rebuilt protocol4 binaries, not production RPCs.

The clock encloses a completed CLI/RPC and client filesystem effects; boot,
flags preparation and workspace construction are outside it. Kernel high-water
RSS is sampled over every daemon thread's children. Parent lifetime high-water
RSS includes boot and is reported separately. The default cap measures private
resident memory, not RSS. A missing child sample is null, not zero.

The small differential compares complete stdout/stderr, file bytes, modes,
symlinks and base/tree/modes/reads metadata for off/on and mapped/loaded,
at head and a historical base, with a nonempty edit/read and intervening
executable-mode changes. Mapped cases must report the bounded planFoot route;
objects/log bytes must remain unchanged.

MOCHID_REFRESH_SNAPSHOTS=0 selects the previous guarded RefreshRetreat plan;
the default selects the equal query plan. MOCHID_REFRESH_FLAT retains P6b's
meaning. Forced diagnostic phase instrumentation itself still evaluates its
explicit canonical baseline; measurements disable that instrumentation.

## Final frozen1786 measurements

Five alternating pairs, same native binary and frozen1745 core, base1740 with
a nonempty edit/read; common40000MiB private diagnostic cap so the old path
can complete. Complete replies, stderr, files/modes/links and workspace
metadata match in every pair; source objects/log remain unchanged.

| Path | Median client seconds | Maximum refresh-child GiB |
| --- | ---: | ---: |
| before | 207.452 | 11.263 |
| after | 35.409 | 1.376 |

The unchanged-plan improvement is5.86x by median client time. Plan medians
are205.701s before and33.314s after. Parent lifetime HWM, including boot, is
3.048/3.062GiB; no claim of a sub1GiB lifetime parent is made. Parent residency
and flags publication are outside this patch. Parent text prefetch is not
added; P6b1788 corrected that attribution after measuring no benefit.

Separate default-cap controls, query reader enabled:1745/base1740edit/read
completed in55.485/44.993s, worker1.348/1.362GiB, zero mismatches. The old
unraised-cap refusal is a refusal, not a completed timing comparison.

Fresh default-cap loaded/mapped controls (all byte-identical):

| Seed/case | Loaded seconds | Mapped seconds | Mapped/loaded |
| --- | ---: | ---: | ---: |
| 1421/base1420 clean | 51.542 | 26.070 | 0.506x |
| 1421/base1420 edit | 47.226 | 20.365 | 0.431x |
| 1745/base1740 edit/read | 77.760 | 44.993–55.485 | 0.579–0.714x |

The independent1421 mapped children peak at1.269/1.268GiB, versus loaded
6.294/6.314GiB. Loaded1745 child peaks at7.129GiB. These are kernel VmHWM,
including inherited resident pages. The1745 default controls preceded the
loaded control; only the old/new raised-cap series is five alternating pairs.
The1421 controls use P5's independent frozen copy and directly compare clean
and nonempty-edit replies, workspace data and metadata across modes. These
tested cases meet the1.2x time gate. P6b retains ownership of the parent item
and its remaining coverage; this patch does not declare that parent complete.

The small parity test is also included in the mandatory fuzzer regression
runner through tools/fuzz/regress/mapped_refresh_queries.sh and receives the
runner's freshly built binaries. Final gate receipts are in the adjacent JSON.


## Production handoff and remaining coverage

The production refresh from1786 hit its time cap; the full pre/post workspace
diff was empty. Its captured main had two heads (1789/1790); a checked pull
into a private core copy later showed1790/1791. The new fast continuation
serves a single main head; the multi-head merge continuation retains the old
fallback. No claim is made that the complete default-mode gate is closed.
C27-R-mapped-refresh-multihead records the remaining production-sized case.

After a fresh mandatory regression pass (22 passed,1 expected,0 failed),
Mochi workspace new --base head --from carried6 changed/added paths into
p7-refresh-ready-20261216 at1792. Three integration edits were withdrawn
beforehand and reapplied as small patches against the new head, preserving
CheckedMerge and LandRefusalAssembly. All6 carried file hashes and modes
were checked. All file transfer used Mochi --from; no files were manually copied between
workspaces.1792 is
the automatic main-head merge, not the performance implementation landing.


## Head1799 consumer-table follow-up

Lead assigned both LocalRefreshViews consumers after P6b's1793 tree cache.
The older per-term figures are historical. RefreshHeadDocs shares one lazy
flat-document table for the exact preview between checkout construction and
both conflict scans. This preserves nonempty local edits, missing entries,
conflicted-side provenance, and tree-conflict fallbacks. The document-only
head-as-snapshot adapter is never claimed to satisfy Rd.Agrees and never
supplies action metadata or side provenance.

doc_eq, view_eq, conflictFiles_eq, conflictFilesLenient_eq and
LocalRefreshViews.readResultMemo_eq are unconditional identities;
view_tab_eq connects the implementation to HeadDocs.docs_eq and
UFlatRetry.view_eq under their existing certificates. The compiler bridge
precedes result/singleClean consumers. All printed axioms are Std3.

The supported Mochi carry into p7-refresh-final-20261216 at1799 retained
all10 carried paths and their modes; three small integration patches preserve
incoming1793 tree caching, memory diagnostics and checked-merge code.
Original LocalRefreshViews source segments match current main exactly.
P5's existing board-file conflict F1954378 remains with its owner.

Five alternating fresh-copy pairs use locally rebuilt head1799 binaries and
the same frozen1745 core, base1741 with a nonempty README edit/read marker.
Both variants include1793 tree caching and the bounded query wrapper; only
the new consumer compiler bridge is disabled/enabled. This isolates the
consumer change and is not a comparison against unmodified production1799.

| Consumer bridge | Median client seconds | Median plan seconds | Maximum child GiB |
| --- | ---: | ---: | ---: |
| disabled | 30.486 | 28.664 | 1.384 |
| enabled | 32.732 | 29.521 | 1.376 |

There is no additional latency win in these consumer-only measurements.
The paired median after/before client ratio is1.0294; every sample, including
the63.738s candidate outlier, is retained in the evidence. The earlier raw
reader's per-term670MB estimate is not claimed as a fresh incremental saving.
All10 requests complete under the default8GiB private-memory cap; the common
hard-time budget is1800000ms, with one planner child. All five pairs have
identical stdout/stderr, workspace files/modes/links and base/tree/modes/reads
metadata; object/log bytes remain unchanged. Parent lifetime HWM includes
boot and is reported separately in the JSON, with no sub1GiB parent claim.

All22 final checks passed: native/default/all-module builds; mapped/loaded/socket
remote suites; refresh/read/mode/side/workflow tests;24 fuzz regressions passing
with1 known expected failure; cross-project/retry/cap tests;60-case crash and
daemon-crash suites; text/TCB/board and frozen statement/definition checks.
no_sorry_text reports0. All11129 existing theorem statements and173 Spec
definitions are unchanged, meaning_exact is true and approved exceptions are0.

The newly added statement-check regression needed
a NixOS fixture repair: its private fake toolchain now includes the running
Python interpreter because the checker intentionally restricts PATH. All13
original policy/provenance assertions pass unchanged; production checker
behavior is untouched. The initial failure log is retained. The existing
limits-test update checks1772's request-local cap refusal and discarded late
results, including unchanged objects/log and a surviving following request.


Detailed current provenance, all10 samples, historical evidence and the22-check
results are in `coord/C27-R-mapped-refresh-p7-reader.json`. The MEM and PHASES
probes still evaluate their explicit canonical reference; disable them when
measuring the selected query plan. The complete parent/multihead default gate
remains a separate P6b/P5 item.


## Landing and concurrent-head integration

Implementation landed in1811 and joined main in1812. The subsequent refresh
refused without changes, verified against a full pre-refresh backup. Mochi
`workspace new --base head --from` carried the two pending paths to head1814.
The entry-file resolution preserves P2's LandRefusalCoherent import, ckpt1809's
streaming implementation, P6b1813's tree diagnostics and planner, and P7's
query-before-AttemptMemo default. The compact-query-disabled control now uses
RefreshTree.plan. MappedRefreshTree.reference_eq and plan_eq identify both
complete guarded planners under the existing load/invariant/cache/table
contracts; original published statements remain unchanged.

The spec/pinned resolution is the exact union of the two previously landed
approval blocks; it adds no new approval. The Python fixture sides differ
only in their comment and retain the same Python alias and assertions.
The upstream text gate now refuses placeholder proofs before publication;
the workflow fixture checks that refusal and unchanged log/objects/base,
then exercises semantic axiom-gain and theorem-loss using an explicit axiom
in its temporary negative-test repository. All22 fresh1816 checks passed, including the mandatory runner (24 passed,
1 known expected failure,0 unexpected failures) and no_sorry_text at0.
The first sandbox run could not start the bounded Cove user-scope daemon;
the complete runner passed with host service-bus access, with every assertion
and known-failure entry unchanged. Both attempts are retained in the evidence.
The statement audit has empty unapproved type/Spec deltas and exact
meaning fingerprints. Its 48 informational fingerprint changes are all from
upstream CkptClone; none belongs to P7. Its 12 approved deltas belong only to the already approved upstream
P2/ckptB1 changes, listed in the JSON; no P7 statement or Spec changed and
this resolution adds no approval.
The five-pair performance evidence above remains source1799.


P5 landed1815/1816 while the1814 gates ran. A second supported Mochi
--from handoff retained the pending changes and P5's RefreshOwnRows import.
The full1814 host-bus fuzz run passed24 cases with1 known expected failure;
the subsequent retry fixture exposed the same upstream text-gate change.
Its first candidate now proves both existing theorems completely; the
competing candidate also adds a new proved t2. Original retry, exact-reply,
no-second-commit and P4-restoration assertions remain, with new assertions
that t2 survives locally and remotely. No text-gate setting or allowlist changes.


Final joined-head1816 default-cap smoke on the same frozen1745 store,
base1741 with the nonempty edit/read marker: one before/after pair,0 mismatches,
complete replies, files/modes/links and metadata identical. The candidate child
peaks at 0.9606GiB under the default8GiB cap. This is an integration check,
not a new isolated consumer timing estimate; all raw results are in the JSON.
