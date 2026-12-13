# Mapped request speed: exact caches and native fresh-land planning

Loaded remains the default from change 818 while this step is gated. The 824
log-accumulation/shared-load fix remains on main. This step is based on 885.

The original launch profiles measured workspace-new 67.974 s and a README land
259.788 s. Landing samples spent 42.34% in List.reverseAux, fixed in 824. Reads
were still decoding whole compact objects and reconstructing root/line graphs.

This step retains compact change metadata, run-length encoded write keys and
packed numeric operation rows for the immutable boot prefix, together with an
exact numeric checkout table. Unsupported values and appended entries use the
current pinned reader. Request-local graph memoization shares repeated reads.
Functional flattening reads operations through a callback without constructing
an Env map for each file. The fallback loader uses an exact object hash cache.

Fresh native land plans use the original virtual submit/land and retry
certificates and an exact successful repair-admission case. Other cases keep
the bounded compatibility planner. The eligibility, metadata, reports and replies
are proved equal under the cache's validity predicate; the cache constructor and
extension lemmas establish that predicate from the original store premises.

The hot integration matrix exposed an additional bulk case: a 6,300-file landing
hit the original 600-second cap. Profiles found repeated Change.writes and compact
edit expansion. The virtual overlay now groups new ops once, captures one new
writer set and shares root snapshots as data. The reply captures its own write
and removal sets once. The test and its time/memory caps are unchanged. The
intermediate shared-overlay binary passed the formerly failing limits suite in
58.229 s; this is diagnostic evidence, not the final timing table.

Relevant exactness theorems include FState.loadHash_eq, packedOp_eq,
packedStamp_eq, preparedCompact_eq, buildFlatTab_eq, flatPrefix_extend,
FL.flatRead_eq, cachedGate_eq, memoHeads_eq, requestStore_eq,
newOpMapGrouped_eq, writersAfterCached_eq, afterLandShared_eq and
droppedOwnKeys_eq. planMemoKeys_sound and opsNativePrepared_sound relate
planning to the unchanged daemon machine. The memory/cache premises are the
existing successful load, store invariant and canonical mapped/text-table
invariants, with validity propagated across successful extensions. No hash
collision-resistance axiom, foreign primitive or new format assumption is added.

The mapped HTTP shell also uses head 885's forge root guard;
noTreeReplyRd_eq identifies it with Flat.noTreeReply under reader agreement.
This preserves HTTP 500 for tree-dependent forge queries on a conflicted main.

The final b552f0e3 frozen binary passes all 16 integration runs: remote, retry,
crash60 and limits, each in loaded/mapped and cold/hot modes. Real startup
selection passes 70 checks with zero mismatches. All 37 audited capstones use
only the standard axioms. The head-885 statement gate preserves 7,753 old theorem
statements and 173 Spec definitions, with zero meaning changes, ok=true and
meaning_exact=true. Text scan: zero; TCB check: 74 entries, 92 files.

Frozen server: b552f0e3e440f4267882d4666ed92ca6b54cc8af7b490f1e6d18290f1df34d6f.
Full evidence: C27-S4-P0-speed2-results.json. The paired Cove harness
uses the same pinned f782 client in both arms, fresh private stores, --hot and
--plan-pool 1. MOCHI_DISK_FLOOR=1G applies to both scratch arms because this shared
disk crossed the ordinary client disk floor; production defaults and all server
caps are unchanged. The original Cove fixture is never modified. Reported parent
RSS excludes bounded children; compatibility fallbacks may still load the full
store in their child.

## Quiet same-binary Cove pair

| Request | Loaded seconds | Mapped seconds | Ratio |
|---|---:|---:|---:|
|workspace-new|5.707|4.145|0.726|
|status|8.111|5.485|0.676|
|README land|13.313|17.451|1.311|
|post-land status|8.037|6.658|0.828|

Parent peak: 4,760,496 -> 903,424 kB; 1,281 comparisons, mismatches 0.
All but the landing are faster than loaded. The landing remains 1.31x; the
1.2x rollout gate is not met, so loaded stays the default. Generated code
confirms duplicate snapshot-object construction in checkedKeys/landWithKeys;
sharing that exact object between the existing checks is the next claimed step.

## Fresh-head revalidation

Refreshed normally from 885 to 892 before landing. Only the already-landed
Store.landMapD and RefreshOpen additions changed engine source; our source and
proofs are byte-identical to the full 7753/173 statement gate. Rebuild: 999 jobs.
All 16 integration runs and the 37-capstone standard-axiom audit pass again;
text scan zero and TCB check 74/92. The 885 timing binary remains the explicitly
identified measurement; no timings are assigned to the rebuilt 892 binary.

Agreed split at the lead request: gates owns mapped workspace-new/status;
codex-s4p3 owns mapped land/refresh; P6 owns stamped footprint-table boot reuse.
The P0 board item records reader entry points and the boot-prefix table caveat.
