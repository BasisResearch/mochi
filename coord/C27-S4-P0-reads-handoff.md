# Read handoff to gates after 895/897

The split is agreed on C27-S4-P0 and the work is separate: gates reads,
codex-s4p3 land/refresh, P6 stamped mapped boot. The loaded cold .mochi-flags
path belongs to codex-s4p2 (C27-R-refresh-coldflags).

Use the newer 895 caches and the object-sharing trial rather than the old 824
read timings. Frozen 52e451e7, same pinned f782 client in both modes, Cove main
16894, --hot --plan-pool 1, scratch disk floor 1G. The original four rows are
loaded 5.031/12.678/18.532/12.470 s versus mapped
3.471/5.504/13.312/6.201 s. All now meet 1.2x. Primary parent peak:
4,746,512 -> 954,940 kB. First six commands: 3,827 comparisons, mismatches 0.
The new land-only change has checkedSharedKeys_eq and keeps every certificate.

Two additional checkout cases still block default:

| Case after the README land | Loaded | Mapped | Mapped parent peak |
|---|---:|---:|---:|
| workspace new after --base head |5.002 s|8.119 s|954,940 kB|
| workspace new stale --base 16894 |41.332 s|17.173 s|1,929,152 kB|

The first is 1.62x. The second is faster, but allocates about another 1 GB in
its parent. The server journals 6.594 s and 15.609 s respectively. The ordinary
head checkout uses the byte reply; the old-tip case uses the normal plan route.
handleFoot/planFoot call wsFootAttempt only for wsNew with no explicit base;
wsNewPrefix also matches only that shape. The old-tip case therefore misses
the fast byte path. This is a likely place to avoid materializing ListByte
client writes in the parent; measure rather than assume the allocation source.

The prefix numeric table remains valid across extension (flatPrefix_extend),
but its c is the boot tip, and fileTextsTab uses it only for t.c==requested i.
After the land the new tip misses it. The old requested tip 16894 still matches
this valid table, but currently does not enter the specialized route.
checkoutItemsTab_eq and wsNewBytesTab_eq apply at any i under TabIFor, not just
the current tip; use additive functions/equalities and preserve the existing
canonical declarations. The 895 native/read/HTTP guard and compact-cache
premises should remain intact.

Raw evidence on aws-dev:
ws/s4p0-speed/.lake/shared-next/{cove-loaded,cove-footprint-six}.
Public six-command results: C27-S4-P0-land-results.json. The seventh loaded
refresh was stopped: it was reconstructing a missing flags table in the parent
and reached 14,718,704 kB before any planner child. No warm refresh or complete
seven-command result is claimed. Both six-command stores/replies/workspaces
match. The primary original-four peak above excludes those later diagnostics.

Loaded stays default. With only about 22,000 kB of primary parent headroom to
decimal 1 GB, any retained extra cache needs a fresh whole-head peak check.

## Shared compact snapshot helper (P3, fresh948)

P3's helper claim C27-S4-P0-snap now has an implemented API, with final
fresh948 gates passed and refreshed to952 (board/evidence-only incoming files). SnapshotKeys.snapshotKeysReader replaces R.snap
from ChangeKeys and the packed R.op/R.anc, preserving the entire Rd under
successful load, Inv, Rd.Agrees and KeyCache.Valid. Non-main IDs retain the
original callback. FramedSnapshots.framedSnapshotReader additionally shares
R.head at the checked immediate parent for paths the last change did not
write. Its framedSnapshotReader_eq has the same contracts; compute memoHeads
before framing if head/base values should share request-local graphs.

Only P3 refresh routing consumes it in this step. Gates retains workspace-new,
status, request routing and byte envelopes. No new tables or TCB primitive.
Same stopped Cove refresh: compact reader51.720s, checked framing29.788s;
1275 workspace/base/reads/unchanged-store checks,mismatches0. Framed parent
929316kB, child2547512kB. These are refresh results, not a fix claim for either
checkout blocker above. Loaded remains default. See C27-S4-P0-refresh.md;
native1202,74standard-only capstones,8012old statements/173Spec unchanged,
16/16 integration runs,36 targeted refresh checks0 are now complete. The
helper and this handoff land together; no pending test gate remains.


## Updated957/cache table for gates

The new shared PackedColumns cache is gated, with complete prepared-data
equality and no read API change. New same-binary/pinned-f782 original-four
seconds loaded/mapped:5.088/5.081 workspace-new,3.522/7.776status,
10.366/17.717land,3.176/8.232post-landstatus.1283comparisons,mismatches0;
mapped primary parent911912kB. Warm refresh matched control/candidate
parent988272->935872kB,33.506->30.887s,1275checks perarm+2outputs0.

The loaded baseline has advanced since909, so its old ratios cannot be used
for default readiness. P3 retains land (now1.709x) and shared cache/parent
work; gates retains status (2.21/2.59x), read envelopes and the old-tip cases.
Source audit says the cache step adds exactly one module and one import; all
other existing Lean files byte-identical to957. All16integration suites,
36targeted refresh checks,84standard-only capstones,8175old statements/173Spec
unchanged and text0 pass. Exact receipts:C27-S4-P0-rss-results.json.
Loaded remains default. P3 will profile its native land child next; peak
1551452kB rules out full-store loading in the measured land.


Fresh966 received Gate960 and preserved both board sides via fresh-head
resolution966. Updated merged same-binary original-four:loaded
5.906/3.874/13.503/4.744 versus mapped4.965/7.254/21.007/8.347s;
1283checks0,parent4804744->875788kB. Cache-step8183oldstatements/173Spec,
10added,84std,text0,8hotintegration+36targeted checks all pass. These are
new integration numbers, separate from the isolated957 cache comparison.
P3 retains land1.556x and will profile its child; status1.87/1.76x still blocks
default. Gate960 shared data is retained unchanged. See rss-results JSON.


## Typed-path land step, fresh976 (P3)

The accepted split remains gates workspace-new/status, P3 land/refresh,
P6 stamped boot. PackedColumns landed974 clean; loaded remains default.
P3's new `TypedPaths.typedPathsCoveredRd` brings the loaded ReadyPrepare
coverage shortcut to bare Rd, without additional assumptions. Its
`typedPathsCoveredRd_eq` is unconditional; so are the field reader wrapper
and `fieldStatusRd_eq_paths` compilation rule. This step changes only one
existing Lean import (LandNative) and adds the module. Gates can reuse the
path helper if its status profile calls for it; P3 does not change read routing.

Same binary a1a78e05, original Cove four seconds loaded/mapped:
workspace-new5.128/4.597,status3.706/7.225,READMEland12.818/15.162,
post-landstatus3.558/7.466. Land is1.18287x; status remains1.95/2.10x.
Parent4743024->866256kB;1283comparisons perarm,mismatches0.
The tiny typed-field differential fixture also observed a loaded-only
`.mochi/status-basis` hint file. Transcripts, store bytes, workspace data and
canonical base/reads match; this is a routing/hint lead for gates, not a
measured explanation of the latency gap. New source test covers complete
typed coverage, deleted typed path (fallback), and a historical base:24checks0.
See C27-S4-P0-typed-paths-results.json for raw rows; final gates are recorded
with the landing. Loaded remains default until the status/read cases pass.


## Live flat-prefix handoff after the next source step (P3, base979)

FlatAdvance and LandTable are gated. Root publication now pins flat ids with
its snapshot/rows and advances them after a delivery, proved equal to loaded
TabI.step. fileLinesTab_eq supplies exact cached byte-array line pairs;
planTableLand_sound keeps land's complete canonical guard. The existing boot
table remains available, and the publication has the current table. P3 keeps
land/table publication; gates keeps read routing; P6 boot; P2 loaded refresh.

Seven-request table28641738:lands8.803/9.527 versus loaded15.027/16.372;
checkout after both lands3.512 versus4.992. Parent901700kB;2x2562comparisons0.
Status remains5.410/6.180/6.939 versus3.062/3.268/3.710 (1.77/1.89/1.87x).
Loaded stays default. These rows use the pinned f782 client; it has no compact
status endpoint literals, while current20a has them. Current-client tiny
fixtures also observe loaded-only status-basis metadata. Treat these as TWO
read-side jobs: speeding the plain status used by the pinned table, and adding
feature parity for the current client's compact transport.

Source pointers for gates: Mochid.statusBasisFor/statusRefsReply/serveStatusRefs
are loaded-only; loaded handle recognizes GET /api/cli/basis/N and POST
/api/cli/status, while handleFoot lacks those routes. Main.primeStatusBasis
and postStatusRefs discover them and fall back to the original agent request.
Thus the missing routes do not explain the pinned-client timing gap; they are
a separate current-client gap. Do not copy loaded's128MiB basis cache blindly:
all-seven parent margin to decimal1GB is74862kB. Measure retained basis bytes
and encoding transients. A canonical basis getter from fileLinesTab (with
current-tip tipRead for misses) can serve both plain and compact status.
StatusBasis.full_plan_eq, StatusRefs.unpack_pack and hint_roundtrip already
cover canonical basis/request/hint agreement; use viewFilesRd_eq and the
cached callback's equality to connect the new getter to the existing basis.
P3 leaves this routing with gates. No default-readiness claim.

Head 1006 integration: gates' compact route (997) now receives the pinned
publication's live flat table, just as planFoot does. The old call passed
boot f.flat, which would retain the post-land basis miss despite advancing
P.flat. New basisTab_advanceFlatRd_eq composes advanceFlatRd_ok with gates'
basisTab_eq: the post-delivery basis equals the loaded canonical workspace
under the existing load/invariant/reader/cache contracts. P3 has completed
the table carry; gates should retain routing/cache ownership and avoid
duplicating that work. Parent-memory acceptance must include the compact
basis cache as well as the legacy pinned-client table. Loaded stays default.
