# C27-R-refresh-peak — codex-s4p2

The hot loaded daemon now computes state and flags in the same first replay.
It publishes the old snapshot and keeps that replay's certified rows, removing
the second full-state load on the first refresh. Claim981 (after one deployment
502 and backoff); fresh984 preserves peer FootStamp and new IxGrow; source is this landing. All gates and final merged-native copy PASS.

All six immutable804 production-copy runs use a full checkout1534files,
base804,no edits/reads,plan-pool1,six Lean threads. Cold means the flag file is
absent; warm uses the exact valid804flag file. No OS cache manipulation.

| Run |boot ms|refresh ms|rows ms|parent peak KiB|
|---|---:|---:|---:|---:|
|before|41788|58945|36654|9333016|
|after|37337|24424|0|4699748|
|after-repeat|36177|23557|0|4704964|
|before-repeat|35526|57745|36172|9325028|
|warm-before|39646|22960|0|4626748|
|warm-after|43411|24268|0|4704288|

Cold reversed-order means:refresh58345->23990.5ms(-58.88%),boot38657->36757ms,
boot+refresh97002->60747.5ms. Maximum parent kernel peak9333016->4704964KiB,
**8.901->4.487GiB(-49.588%)**. Sampled parent private means9320630->4680544KiB.
Both candidate cold runs have zero flags replay during refresh. All6complete CLI
replies,134ordered flags,1534file bytes and objects/log bytes are identical.
No batch,44093logbytes,zero wait/replan. Child timing is not claimed faster.
This removes a replay, not just moving the same extra work to boot: combined
boot+request improves36.25s. Warm request22960->24268ms stays in the same23-24s
range; warm boot39646->43411ms is retained, not presented as an improvement.
Hot boot intentionally computes its own certified seed even when a disk cache
exists; it never trusts a warm cache to avoid constructing its first state.
Host fleet load is uncontrolled, so keep every sample and distinguish the
isolated cold ABBA effect from warm single samples.

`PeakReplay.py` samples boot and refresh separately every0.5s, recording parent
and child VmRSS,VmHWM and private memory. The headline peak is the parent's
kernel VmHWM (captures peaks between samples); private peaks are sampled.
Parent and child RSS are never added because inherited pages are shared.
The candidate retains one roughly4.3GiB loaded state, not a sub1GB mapped daemon;
P3 owns the steady loaded-state removal. No production box mutation or replay.

`Remote/BootRowsOnce.lean` adds `BootRowSeed.correct`: an erased certificate
that the supplied rows and state are precisely old `loadRows` on the snapshot's
exact bytes. `loadRowsTreeB_state` proves the state projection equals old
`FState.loadB`, including exact errors, for arbitrary object/log bytes.
`bootSnapshotRows_eq`/`bootSnapshotRows_bytes` preserve every snapshot field.
`fastBootArraysRows_eq`,`fastBootNextRows_eq`,`dNextRows_eq` project exactly to
the old clean, fast and recovered protocol continuations, for every input.
There are no caller validity/uniqueness/causal assumptions and no new axioms.
All old `Mochi` source files are byte-identical; no old theorem/Spec definition
is changed. The daemon's shell installs the certified seed in its existing
flags cache before first publication. Normal requests/commits and non-hot boot
retain their old values. The existing cache extension handles later landings.
The old flags fallback remains a compatibility path; normal hot boot/recovery
now always starts with the full table, rather than relying on a disk cache.

The new native helper calls `loadRowsTreeB` exactly once and calls no separate
FState loader; both recovery hooks reach this helper and cache installer.
Certificates disappear from native data/arguments.328new native boot cases
compare snapshots,rows,fast/recovered continuations and seven dirty marker kinds,
including every object/log truncation,malformed payloads,duplicates/missing objects
and illegal lands. Zero mismatches. Kernel equality additionally covers all
internal fields beyond the serialized native comparison.

Verification PASS: explicit native `nice lake build mochi mochid`,default,
8259existingtheorems/173Spec definitions unchanged,meaning_exact=true,
all6newlemmas only propext/Classical.choice/Quot.sound,no_sorry_text0,
TCB74entries/92files,board,linkedcaller checks(negativeoldbinaryrefused),
four ordinary integration suites plus all four hot variants. Ordinary crash:
60edits,63attempts,3kills,1originalreplyretry,6quietchecks; hot crash:
60edits,63attempts,4kills,6quietchecks. Every acknowledgement exactly once.
328newboot cases plus19172previous native cases:19500total,mismatches0.
No own heavy copy overlaps a build/fullgate. Source hash manifest(710Lean
files) unchanged through final validation; all oldMochi source bytes and the
oldMochid theorem/following code are byte-identical to head984. PeerFootStamp
and newIxGrow preserved. No new trusted file,axiom,FFI or oldSpec change.

Final merged984 Linuxbinary: `/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-refresh-peak/mochid.head984`,
12005168bytes,SHA47fb847b484ed067040ae34bc4e8de3bc5c770513ee2ac5fbe762f237aaef636.
Exact binary copy:boot36649ms,refresh22430ms,
rows0ms,child22407ms,parentpeak4698832KiB.
All7copiescompleteCLIreply/134flags/1534files/storetapes identical; keep this
merged sample separate from the isolated ABBA mean. Raw memory samples,gates,
proofs,frozenbinaries,receipts,flags/manifests live in `.worker/c27-refresh-peak/`.
One loaded roughly4.3GiB state remains; no sub1GB memory claim. P3 owns that
steady-state work. ItemsC/itemsc,P6tables,P5replan,gates/pool sizing untouched.
ParentC27-R-refreshcost stays active; this child item is done.
