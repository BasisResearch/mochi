# Refresh ownership without expanded edit lists

`RefreshOwnRows` filters ownership from `(change id, Meta)` rather than retaining
`readStore`'s expanded changes. It preserves the old first matching change,
including duplicate IDs, missing rows and inconsistent reader slots. Empty rows
return before item construction; owned rows use the existing hint predicate
without repeating the owner filter.

The new functions `labels`, `ownRow`, `hints` and `openItems` have equality proofs
`labels_eq`, `ownRow_eq`, `hints_eq` and `openItems_eq`. The compiler bridges
`openItemsOwn_eq_metadata`, `openItems_eq_metadata` and
`openItemsFast_eq_metadata` are whole-function equalities. All seven are
unconditional and use only the standard Lean axioms. No reader health,
canonical-prefix or agreement premise is added. Existing definitions and
statements remain unchanged; the two existing source edits add imports only.
Generated native C calls the metadata helper in both refresh consumers.

The exact numbered 1812 baseline includes P7's landed query wrapper and preview
documents. Both binaries use those changes; this table measures P5's additional
step. The immutable 1745 production copy has 3,833 files; the workspace starts
at 1741 with a real README edit and read. Each daemon uses the default 8 GiB
child cap and deadline. Fixture tests held both shared locks in the standard
order. All six complete RPCs succeeded with zero differences in replies,
stderr, contents, modes, links, base/tree/modes/reads/start/created/project metadata, or objects/log
bytes. The source seed was also unchanged.

| Case / order | Client wall before → after (s) | Plan before → after (s) | Child RSS before → after (GiB) | Sampled private before → after (GiB) |
|---|---:|---:|---:|---:|
| No owned rows, A/B | 34.71 → 50.19 | 20.98 → 29.46 | 1.332 → 0.944 | 0.899 → 0.744 |
| No owned rows, B/A | 25.88 → 28.12 | 17.54 → 19.18 | 1.370 → 1.045 | 0.902 → 0.783 |
| 24 owned rows, A/B | 63.23 → 56.33 | 46.92 → 39.92 | 1.424 → 1.456 | 0.954 → 1.021 |

The no-owner RSS reduction repeats. There is no additional latency win: the
first pair slowed alongside the unchanged historical-status preflight, and
the reverse-order pair also increased wall and sampled child CPU time
(23.92 → 25.67 s). The owned-row pair is faster with essentially unchanged
RSS and a higher private sample. This is a narrow memory tradeoff, with every
sample retained in the JSON evidence. P7's wrapper supplies the large default
refresh memory reduction; P6b retains the parent/multi-head continuation.

RSS includes shared pages; private samples run every 20 ms. Request parent RSS
and cold-first-use parent HWM are separate JSON fields. These cold test stores
omit persisted footprint caches, so their boot HWM is not a production boot
measurement. Binary and store hashes, full result rows and proof names are in
[C27-R-mapped-refresh-p5-owners.json](C27-R-mapped-refresh-p5-owners.json).

Final gates pass: native and default builds; all 11,299 prior theorem statements
and 173 Spec definitions unchanged, exact meanings and no approval exceptions;
all seven new proofs use standard axioms; text scan 0; TCB 98 entries/129 files;
board 426 valid items. Fresh unmodified host regressions: 24 passed, one known
expected textgate-scope failure, zero unexpected failures. Final source and
executed binary fingerprints remained exact throughout the checks.

The metadata change landed1815; P7’s1817 merge closed its Root conflict and
L1815 flag. The follow-up starts from that exact numbered main. All protected
Lean sources, pinned approvals and the policy-test fixture are byte-exact1817.
No duplicate planner is added. P7’s existing `MappedRefreshTree.reference_eq`
and `plan_eq` retain the original snapshot/invariant/cache/table contracts.

The remaining gate gap is observability: comparing equal replies with a
selector toggled also succeeds when the selector is ignored. The daemon now
records its selected queries/tree/indexed entry for mapped refreshes, and
the existing parity regression requires tree and query entry records in the
respective controls. All original output checks remain. The incoming1817
checkpoint streamer, planner code and refusal/deadline guards are unchanged.

Final native, actual-parent kernel, selected-entry controls, production-copy
and fresh unmodified host regression results are being collected before
publishing this follow-up.

The final390f9fb6... binary completes both entries on the frozen1745
production copy at the default8GiB/deadline, with actual entry records
and zero mismatches in replies, stderr, files/modes/links, metadata and
objects/log bytes (including start/created/project metadata):

| Entry | Client wall (s) | Plan (s) | Child RSS (GiB) | Sampled private (GiB) | Request parent RSS (GiB) |
|---|---:|---:|---:|---:|---:|
| tree | 65.48 | 53.06 | 6.231 | 5.782 | 0.765 |
| queries | 32.45 | 21.24 | 0.920 | 0.659 | 0.853 |

This paired entry comparison uses the same final binary and does not
claim a new loaded comparison. Final-source selected-entry positive passes;
the old native negative passes all ordinary parity checks then fails exactly
for the missing entry record.

Final follow-up gates PASS on exact1817 source: native1764/default900;
all11,318 prior statements and173Spec definitions unchanged, no added
theorems, no approval exceptions, exact meanings; text0; TCB98/129; board427.
Fresh unmodified host regressions:24passed,1known expected textgate-scope
failure,0unexpected. Source and executed binaries stayed exact through all
checks. No inherited conflict remains in the follow-up workspace.
