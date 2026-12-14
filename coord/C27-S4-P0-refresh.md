# Mapped refresh over compact snapshots

Owner codex-s4p3. The split is published in897 and938: gates owns mapped
workspace-new/status; P3 land/refresh and the additive shared snapshot helper;
P6 stamped boot; codex-s4p2 loaded cold flags and lenient tree reports.
Loaded remains default (818). Repair938 retained loaded reads929, refusal
journals930, flags926/928 and stamped boot933; no open F remained. This work
has now refreshed cleanly from938 to948, retaining all new replan/tree code.

The old mapped snapshot callback closes over changeAtMS. Its per-file op
cache decodes writer CObjs, including the large initial import, repeatedly.
The new SnapshotKeys module reconstructs historical snapshots from existing
ChangeKeys, packed R.op and R.anc instead. snapshotOwnKeys_state identifies
each own step with applyOwn, snapshotMapKeys_eq identifies its fold with
frozenSnaps, and snapshotKeysReader_eq preserves the entire Rd. Outside main,
the callback falls back unchanged. This helper is available separately to
gates; command routing and byte envelopes remain with that owner.

FramedSnapshots adds a checked immediate-parent case. If the last two main
entries are distinct n,h, headIs=some h and deps(h)=[n], then for any path not
in h's writes, snapshot_parent_no_write proves snapAt h p=snapAt n p. The
frame soundness proof links that result to R.head and R.snap via the original
reader agreement. framedSnapshotReader_eq preserves Rd and otherwise uses
SnapshotKeys. memoHeads runs before framing, allowing unchanged parent paths
to share the request's computed head graph. This cache lasts one attempt.

The other additions retain the same complete guarded plan:

- reloadPlanHash_eq unconditionally preserves reloadPlan, including errors;
- openOf_none and mkOfGT_refresh_nil_eq justify empty request-local rows only
  when metadata excludes this workspace and the frontier is a singleton;
- memoSnapshot_eq, refreshReadStore_eq and planRRFCached_eq preserve the
  original reader and gate; non-main/invalid bases skip eager snapshot memo;
- planRefreshFramed_sound returns exactly RepairGate.guardB req T
  (mkOfGT prov rows none none now req T).

No global empty-flags assumption is made. Historical workspaces, multihead
stores, supplied rows and other commands preserve their original path.
The top-level proof uses the existing RelF2, InvSnap and KeyCache.Valid
contracts. Reader reconstruction additionally discharges successful load,
st.Inv and Rd.Agrees through those contracts. No new axiom, TCB primitive,
file format or callback oracle; standard Lean axioms only. Existing theorem
statements and canonical definitions remain unchanged.

## Cove measurements so far

Each row uses the same stopped Cove objects/log and a workspace based at16894,
with current head16895. Scratch daemons run --footprint --hot --plan-pool1;
boot is excluded, caps are unchanged, only the scratch disk floor is1G.
The request is refresh stale. No heavy proof/test job from this worker runs
concurrently with the quiet measurements. Shared-host fleet load is external.

| Stage | Request seconds | Parent peak kB | Child peak kB | Checks / mismatches |
|---|---:|---:|---:|---:|
| Hash fallback only |66.375, memory refusal|899744|9236520|incomplete|
| Request-local rows plus head/base memo |208.615|899252|3305944|1275 /0|
| Compact SnapshotKeys, fresh938 |51.720|932960|3280284|1275 /0|
| Checked parent framing, fresh938 |29.788|929316|2547512|1275 /0|

The 1275 checks compare all1271 workspace files, base/reads, and unchanged
objects/log against the completed loaded checkout of16895 from the same
store. They do not constitute a full-wire-reply or loaded-refresh timing
comparison. The complete plan equality is proved. Earlier stages include
older peer versions and are progress measurements, not isolated attribution.
Framed binary SHA256:
e88b21a4dab2168ecf1678a081b5481cb41b410c5a2a2eafb89157a5cce1070b.
Its frozen copy and logs are in ws/s4p0-snap-fresh/.lake/refresh-framed-cove.
The matched loaded cold refresh on this same binary completed245.158s,
including199.586s rebuilding missing flags and43.513s in its child planner.
Parent peak9294424kB, child7653320kB. Both arms have1275 checks0 and identical
client stdout/stderr (two further comparisons0). This cold-only ratio is0.1215;
it does not establish warm request speed. Exact results are in the adjacent
C27-S4-P0-refresh-results.json.

Before framing, all16 cold/hot integration runs (remote,retry,crash60,limits)
and the24-check loaded/mapped runtime test passed. The new test now also
refreshes the immediately preceding revision, with one changed and one
unchanged file, while a different workspace has an open stale landing. Final fresh948 gates all pass: native1202 jobs,74 standard-only axiom reports,
no_sorry_text0,TCB74/92,16/16 cold/hot integration runs,36 targeted runtime
checks with mismatches0. Full pristine938 comparison preserves8012 old
statements and173 Spec definitions;0 meanings changed,ok=true and
meaning_exact=true (130 added theorems include concurrent peer additions).
Refresh948->952 changed only board/evidence files; all712 gated Lean and
integration inputs are unchanged. Board check:249 items, no errors (two
existing missing-ord notes). Frozen fresh binary SHA256:
501ebbe778a2240bcdf05d449995aae55ac6caa32bfcbbefec7089a64138274b,
at .lake/refresh-framed-head948/runtime/bin/mochid in this workspace.
This is an opt-in implementation step; no default readiness is claimed.
The exact validated flags table from the cold loaded run is copied to both
arms for the next fresh-binary warm comparison; it is not synthesized.


## Warm953 comparison and remaining parent gate

Source953 landed clean; workspace status noedits/allonmain. The same frozen
501ebbe7 binary and pinned f782 client, actual47-byte validated flags table
in both stores, clients reset to16894: loaded36.413s versus mapped36.637s
(1.0062x). Both complete,1275workspace/store checks perarm plus two client
output comparisons,mismatches0. The fresh mapped parent peak992432kB is
1016250368bytes, above decimal1GB; child2514788kB. Loaded parent4803180kB,
child7121040kB. This is a new integration measurement, separate from the
older938 cold result. See C27-S4-P0-refresh-warm-results.json.

P3 claims C27-S4-P0-rss before any further code changes, to trace and reduce
the fresh parent retention. Parent ready833MiB, request-start928MiB; the
extra allocation appears before the child, which does all34910ms planning.
This is an observation, not yet an allocation attribution. Gates retains
read command/envelope work, P6 stamping, P2 loaded flags/tree reports.
Loaded remains default. An updated original-four Cove pair is next; no
full-table/default-readiness claim is made.
