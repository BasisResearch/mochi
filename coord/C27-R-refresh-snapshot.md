# C27-R-refresh-snapshot

Owner: codex-s4p2. Parent C27-R-refreshcost stays active.

## Result

On the identical production-prefix 804 refresh, matched source 965 ABBA replay
reduced mean request time from **82.261 s to 69.921 s (15.00%)**. Cold flags
reconstruction fell from 60.9585 s to 48.571 s (20.32%); child planning was
unchanged, 21.2835 s versus 21.3305 s. This is another12.34 s of request time,
measured separately from the lead's84.7 s merged-copy result and the earlier285 s.

| Run order | Boot s, outside request | Cold flags s | Child s | Request s |
|---|---:|---:|---:|---:|
| control965 |41.068|60.493|20.756|81.269|
| shared965 |34.152|48.165|21.096|69.274|
| shared965 repeat |35.414|48.977|21.565|70.568|
| control965 repeat |37.065|61.424|21.811|83.253|

Each run returned the same complete CLI JSON reply and 134-row flags table, preserved
all 1,534 checked-out files byte for byte and left objects/log unchanged.
There was no commit batch, queue wait, replan or publication. One own heavy
replay ran at a time, without own proof builds; fleet load is uncontrolled.
Small source editing and byte verification occurred during the repeats.

Peak parent RSS was 9,345,704 KiB in the controls and 9,364,656 KiB in the
candidate (8.9308 GiB maximum). Parent/child RSS is not summed: inherited
pages are shared. This change claims time savings, not memory savings or the
mapped-daemon memory goal. P3 owns the loaded-state removal.

## Finding and implementation

An isolated reference-loader decomposition on 965 put dependency-map creation
at 20.291 s, of which18.680 s was 208 multi-dependency landings, versus 1.611 s on
single-dependency landings. Head updates were2.169 s. A finer diagnostic put
19.329 s in dependency merges,0.747 s collecting keys and 0.353 s applying the
change's own edits. Its final12 s overlapped a baseline native build, so the
finer values identify the location, not an isolated performance result.
The whole HTTP comparisons above have no such build overlap.

A dependency merge traversed the right line snapshot's entire operation
history even when both snapshots shared the same history. New
`FL.joinShared` compares their `opsRev` lists with the existing core
`withPtrEq` accelerator and exact list-equality fallback, returning the left
snapshot when they agree. Different histories use the original merge.
Map insertion order and head updates remain the original operations.

This shortcut needs the left snapshot's membership index to contain its
recorded operations. `FState.SnapsHave` is an erased certificate established
on the empty store and preserved through every successful submit and land.
New certified replay functions use it only for dependency merges. No
well-formed environment, unique op ids, causal ordering or consistent
right-hand index is assumed. No global replacement of the general merge is
registered, so arbitrary existing callers retain the original function.

In our patch, all old Mochi source files are byte-identical to their clean base. The only
old runtime source edit is one import in Mochid.lean. New functions are in
`Mochi/Impl/Fast/SharedJoin.lean` and `Mochi/Hot/BootShared.lean`.

## Proof obligations

The 26 new lemmas include `FL.joinShared_eq`, `FRC.joinShared_eq`,
`FState.mergeShared_eq`, `FState.landMapShared_eq`, `FState.landShared_eq`,
`bootSharedStep_eq`, `bootSharedFold_eq` and the final
**`loadRowsSharedB_eq_loadRows`**. The final equality holds for arbitrary
object/log bytes and preserves the complete result: errors, every FState
field, and ordered flags. It has no caller assumptions. The helper's left
index premise is discharged by the replay certificate, not delegated to the
shell. All26 proofs use only propext, Classical.choice and Quot.sound.

The csimp theorem `loadRowsHashB_eq_shared` selects the proved loader before
both daemon callers compile. Native disassembly confirms both callers,
the certified replay/dependency chain, the pointer/list comparison and the
original merge fallback. Certificates disappear from the executable.

## Validation

On965: native/default builds PASS; full statement gate preserves 8,183 old
statements and 173 Spec definitions, meaning_exact true, no changes approved
or needed; all 26 standard-axiom audits PASS; no_sorry_text0; TCB 74 entries /
92 files; board check PASS. All four integration suites PASS (remote, retry,
limits, daemon crash). Crash recovery:60 acknowledged edits,63 attempts,
4 daemon kills,6 quiet checks; each acknowledged landing present exactly once.

Native differential checks:2,048 joins, including inconsistent right-hand
indexes, and 368 loader inputs, including malformed/truncated objects/logs,
duplicate ops/dependencies, missing ids and concurrent merges: mismatches0.
The original join body has a separate name to retain an independent oracle.
The existing2,000 tree and 328 cold-loader cases also print mismatches0.

The combined clean-head 969 copy completed in **69.363 s** (cold49.232 s,
child20.117 s), boot41.209 s outside the request. Peak parent9,292,116 KiB,
child6,840,880 KiB, separate private peaks9,286,836/2,676,612 KiB. Full reply,
134 flags,1,534 checkout files and unchanged store matched all controls.
All clean-head 969 gates PASS again: native/default, full statement/meaning
check (8,183 old theorems / 173 Spec definitions unchanged), all 26 standard
axiom audits, text 0, TCB 74/92, all four integration suites, linked callers
and all 4,744 native cases. Final crash test: 60 edits, 65 attempts, 6 daemon
kills and 6 quiet checks, every acknowledgement exactly once. The reference
land profiler builds too. This binary preserves P5's Init-only
Compat.StringTrim binary-size fix (the only existing Lean-source change
between965 and 969). The combined native binary is
`.worker/c27-refresh-snapshot/mochid.head969`, SHA256
`130d47e69abb8ae98dc0bd292afba9121ae451d2529d862fbe65061755111acb`,
11,956,024 bytes. Its merged result is kept separate from the isolated ABBA effect.

## Reproduction and coordination

Use `tools/diag/c27-refresh-profile/.lake/build/bin/refresh_land_profile` to reproduce the
reference rank (build its named Lake target first); it deliberately measures
the original dependency merges. `shared_join_check` runs native comparisons;
`check_shared_calls.py BINARY` checks the linked candidate.
The exact HTTP replay uses `tools/diag/c27-conflict-enum/replay.py` with the
immutable804 objects/log and complete enum-refresh fixture, as documented
in that directory. Complete measurements/hashes accompany this report in
`C27-R-refresh-snapshot-evidence.json`.

Claim 969 landed cleanly. An initial965 board-conflict mismatch refused land,
resolve and edited refresh without writing anything. Saving all own edits
allowed the normal unchanged-workspace refresh to clean 968, then claim969.
The attempted peer-board merge was never published; clean main is preserved.

No itemsC, mapped footprint-table, replan, commit-lane or binary-size edits.
The next profile should split the remaining48.57 s cold phase; the reference
rank points to strict cleanliness17.027 s, stale11.040 s, submit10.267 s and
objects7.247 s. These diagnostic numbers are not added to HTTP timings.

Source **971** completes the sub-item. The broader refresh latency
criterion remains open; no new gate or server acceptance policy is introduced.

## Receipt and current deployment binary

Source971 landed with no file/tree conflicts, and a stale import read through
concurrent970 (Remote/ReplanPrepared). Source workspace status is clean at971.
A fresh workspace on the automatic merge-head972 received970. Its only runtime
delta is a new proved-equal resolve-selection/callback path, outside refresh.
All220 files in our proof import closure and the generated C of BootShared,
SharedJoin, BootRowsFast, Store and Lines are byte-identical to the measured
implementation. No source file changed during this revalidation.

All gates passed again on972: native/default, full comparison preserving8,183
old theorems and173 Spec definitions with meaning_exacttrue, all26 own proofs
using only standard axioms, no_sorry_text0, TCB74/92, four integration suites,
linked callers and4,744 native cases with zero mismatches. The comparison also
includes10 new peer970 lemmas. Crash recovery:60 edits,66 attempts,9 daemon
kills,6 quiet checks; every acknowledgement present exactly once.

The exact deployment binary's copy replay took **76.800s** (cold55.288s,
child21.485s); boot38.035s is outside the request. Parent peak9,281,248KiB,
child6,808,496KiB; private peaks9,268,224/2,652,864KiB, not summed. The full
CLI JSON reply,134 flags,1,534 checked-out files and unchanged objects/log
matched all earlier runs. This slower merged sample is retained; the isolated
ABBA result stays82.261->69.921s, not replaced by the quietest sample.

Linux binary:
`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-refresh-snapshot/mochid.head972`

SHA256 `3e2cf6e7c2ca88ee107d3d3981755ed242ea4e36956fe8352181bafc9dc0c046`,
11,970,248bytes, executable. One initial attempt never started because a copy
lost its executable bit; mode was corrected without changing bytes, and the
successful exact-binary replay above followed. No production box was changed.

This documentation-only acknowledgement is forL971 from head972. All runtime
source is exactly main's972. The parent refresh item remains active; the latest
cold55.3s is still the largest aggregate phase and needs its next split.
