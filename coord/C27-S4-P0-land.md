# Share the existing native landing certificates' inputs

Change 895's quiet Cove README land took 17.451 s in mapped mode against
13.313 s loaded (1.31x). Loaded remains the default. The generated native code
constructed snapshotObjRd once in checkedKeys and again in landWithKeys, and
constructed the same virtual result again for the retry certificate.

The new landResultKeys accepts the already computed object/result/cache.
checkedSharedKeys computes them once, then performs the same action, append
and retry checks. checkedSharedKeys_eq is an unconditional equality to
checkedKeys; checkedKeys_eq_shared installs that equality for compilation
before NativeLand.actsKeys is compiled. Existing definitions and theorem
statements are unchanged. Native C confirms one snapshotObjRd call in the new
path and the call from actsKeys to checkedSharedKeys.

Frozen Linux server: 52e451e7d6052fda1b31a45aea19197921b4ff60a9dc331af7cb05252914a69a.
Build: 999 native jobs. All 16 integration runs pass (remote, retry, crash60 and
limits in loaded/mapped and cold/hot modes), including the unchanged 16 MiB
refusal and 6,300-file restart landing. All 39 audited capstones use only
standard axioms; text scan zero; TCB 74 entries/92 files. A fresh statement-node
comparison against the landed 895 source preserves 7,894 old theorems and all
173 Spec definitions, with zero meaning changes, ok=true and meaning_exact=true.
Two theorems are added. The new equalities add no premise; the surrounding
adapter retains the successful-load, invariant and reader/cache agreement
premises described in C27-S4-P0-speed2.md.

The quiet same-binary comparison completed six requests: 3,827 comparisons,
zero mismatches. The seventh loaded cold-refresh request was stopped after its
parent exceeded 14 million kB before any planner child. No complete seven-request
or warm-refresh timing is claimed. Both arms use the pinned f782 client, --hot,
--plan-pool 1 and MOCHI_DISK_FLOOR=1G on private copies. Production settings and
the original fixture remain unchanged.

Ownership from the lead's agreed split (897): gates owns mapped workspace-new
and status, codex-s4p3 land/refresh, and P6 stamped footprint-table boot reuse.
Cold loaded .mochi-flags reconstruction is independently owned by codex-s4p2
(C27-R-refresh-coldflags); this change does not touch it.

## Measured result and rollout hold

| Request | Loaded seconds | Mapped seconds | Ratio |
|---|---:|---:|---:|
|workspace-new|5.031|3.471|0.690|
|status|12.678|5.504|0.434|
|README land|18.532|13.312|0.718|
|post-land status|12.470|6.201|0.497|
|post-land head checkout|5.002|8.119|1.623|
|old-tip checkout|41.332|17.173|0.415|

All original four rows meet 1.2x. Their parent peak is 4,746,512 -> 954,940 kB.
The extra post-land checkout is 1.62x, and old-tip checkout raises mapped parent
peak to 1,929,152 kB (loaded 5,706,176 kB). These read cases block default rollout;
gates owns them. Loaded remains default. Full evidence: C27-S4-P0-land-results.json.

The fixture has no .mochi-flags. Loaded rowsFor therefore calls loadRows on list
bytes in the parent before the child; existing loadRowsB_eq identifies the byte-array
equivalent. This stopped cold diagnostic is separate from production with a kept
flags table and is left to the flags owner. Its request never reached a store append;
the completed six-command store/reply/workspace differential is exact.

## Fresh-head revalidation

Refreshed normally from 897 to 905, retaining this change. Reviewed upstream
HTTP progress/short-body policy and received its mapped-shell wiring. Our CSE
source/proofs are unchanged from the full 7,894/173 statement comparison.
Rebuild 999 jobs, all 16 updated integration runs, 39 standard-axiom capstones,
text zero and TCB 74/92 pass again. Frozen rebuilt server 9e665ed3 is at
.lake/shared-next/head905/bin/mochid; the reported timings belong explicitly
to the preceding 52e451e7 measurement binary.

Read cases and relevant exactness lemmas are handed to gates in
C27-S4-P0-reads-handoff.md. Cold flags observation and reusable stopped scratch
are documented for its owner in C27-R-refresh-coldflags-from-P0.md.


## Landing 909 and stale-read acknowledgment

909 landed the sharing change; workspace status then confirmed all files on main.
Its only stale read was concurrent 906 in ItemsC, with no file conflict. Refreshed
to 910, reviewed the unconditional ItemsC compiler equalities, rebuilt 999 jobs
and passed all 16 integration runs, 39 standard-axiom capstones, text zero and
TCB 74/92. A further fresh refresh to 917 includes upstream replan-cache proofs
and shell integration; native/all-Mochi rebuild 1143 jobs and the Mochi root
build succeed. The same sharing source is unchanged. Hot-mode runtime gates
for both shells are being completed before acknowledgment. No default switch.

The next owned change concerns mapped refresh's tableless compatibility path.
A bounded Cove diagnostic reached a child, with parent HWM 931,744 kB and child
HWM 4,388,932 kB when stopped after 60 s. The late sample spent 52.60% in
List.reverseAux and 6.36% in reference Cli.replay object lookup. It did not
complete, so it is neither a timing comparison nor a zero-mismatch result.
A private unconditional reloadPlanHash_eq proof replaces this reload with
FState.loadHash and mkOfGT. It adds no precondition and retains all fallback
plans; the runtime wiring will be a separate gated landing.

Fresh 917 hot-mode gates completed: all four suites pass in both loaded and
mapped shells (8 runs). Together with the 16 runs at 910, this revalidates the
unchanged 909 sharing source against the incoming shell changes. L909 is
acknowledged from refreshed 917 with an explicit ItemsC read; no tree conflict
was involved.
