# Mandatory joined-tree admission

P5, claim 1791; final source staged on numbered 1793, preserving P6b. P2 retains
`tools/site/mochid/mochi-statement-check`; this change does not edit it.

Pinned multi-head stores refuse raw refresh, head checkout, claim/release
and low-level merge-heads unless the checked driver supplies a version-2
receipt for the exact current frontier. The checks run before store, audit or
workspace effects, in local loaded/mapped/fallback, loaded and mapped daemon
workers, and one-shot/inetd. A correct bare head witness is insufficient.
Internal remote retry checkouts also require server capability 2. New clients
refuse old servers before sending a publisher. Direct merge/publishing snapshot
and legacy head-based land/resolve refuse in pinned stores: a head-only check
cannot certify arbitrary submitted edits. Ordinary numbered land/resolve retain
their existing gates; reads, single-head and unpinned workflows retain theirs.

The deploy-from-Mochi script now uses `head-view.py`: an explicit `--view`
checkout and a build stamp from the largest real frontier ID. Its old local
merge for a synthetic build ID would be refused by this policy. The helper
checks the view marker and never falls back to publication. Public-command
fixtures verify the two-head checkout leaves objects/log byte-identical and
reports an actual head ID. Other raw automation receives the same refusal as
an interactive client; it cannot bypass admission.

`tools/checked_refresh.py OLD_SPEC WORKSPACE --remote URL --out REPORT.json`
now delegates to `checked_merge.py`. Use `--local` for a local store,
`--baseline-change N` for a baseline outside a numbered workspace, and
`--command new|claim|release|merge-heads` for other implicit publishers.
The driver builds a read-only joined view, the independent baseline and every
current parent, then requires exact empty type, Spec, approved and meaning
deltas from real LeanFacts checks. Every parent is necessary: the regression
where only one parent introduced a theorem passes the old baseline check but
fails that parent's meaning check. Request-local node reuse requires identical
complete source path sets and bytes. Failed results are never promoted.

The new pure `RequiredMerge` guard preserves the entire old plan when admitted
and returns no batch or server actions when refused. `pinned_eq`, `required_eq`
and `readRefusal_eq` connect mapped and loaded observations under the existing
reader agreement and loaded invariant. `guard_eq_old`, `guard_checked`,
`admitted_eq_old` and `requestGuard_eq_old` prove admitted identity.
`RequiredMergeQuery.queryRefusal_eq` uses the existing observational tree
projection for mapped detection, avoiding raw predecessor expansion; its
premises are the existing load, invariant, reader and valid-key-cache contracts.
All new proofs use only standard Lean axioms. Existing statements and Spec
definitions are retained.

The checker/receipt producer remains trusted shell code. The daemon validates
the receipt and immutable head IDs; it does not elaborate Lean or authenticate
maliciously forged verdicts. This closes accidental raw-client bypasses. The
assumptions and two Python entry points are explicit in `docs/TCB.md`.

The regression uses public commands to construct stores, enables `spec/pinned`
after creating intentionally incompatible parents, and uses real Lake/LeanFacts.
It independently encodes protocol 4 to bypass all client guards. It checks
missing/malformed/failed/incomplete/wrong-head receipts, bare witnesses, legacy
land/resolve, type and meaning drift, parent-only theorem drift, stale/racing
heads, old peers, positive checked refresh/head checkout/merge-heads, and exact
store/audit/target preservation on raw refusals. It covers eight HTTP fixtures,
four local fixtures and inetd. Final gate verdicts accompany this report.

Mapped refresh memory remains a separate open task. P6b owns retreat/base/live
tree planning; P7 owns the outer RefreshSnapshots reader wrapper; P5 resumes
retention profiling of table/text producers and packed reply construction.
The default 8 GB child limit is unchanged. No claim that the roughly one-second
text-prefetch producer explains the earlier cold-plan gap or the 8.8 GB peak.

Final gates: direct 1793→candidate checks all 11,197 old theorem statements
and 173 Spec definitions, with all change/meaning/approval arrays empty and
meaning_exact=true. The independent 1789 comparison also passes (11,195 old
theorems). All existing spec/Mochi sources are byte-exact to 1793; only two
modules and root imports are added. All 16 new proofs use standard axioms.
Native build1746/all-module build1181, text0, TCB98 entries/128 files, board
layout, loaded/mapped remote parity, deployment shell parse and fresh full
host regressions pass:22 passed,1 pre-existing expected text-scope failure,0
failures,0 new allowances. Full verdicts: C27-R-raw-merge-gate.json and
C27-R-raw-merge-gate-statements.json. The old active claim is on parallel1791
and is intentionally not recreated at1793; its completion update follows
on its original lineage after the feature receipt.
