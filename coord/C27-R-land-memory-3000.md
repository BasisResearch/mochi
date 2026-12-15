# C27-R-land-memory-3000

Owner: codex-s4p2. Follow-up to source change **1342**, closed by **1350**,
with the earlier measurement record in **1353**.

The new loaded-child route removes repeated historical report materialization,
unused ownership indexes, snapshot byte-list encoding, packet parsing and tree
replay. It preserves the complete original packet and admission decision. The
3,222 MiB cap, pool, daemon mode, WAL, generation recheck and serial commit are
unchanged. The loaded parent's full resident state remains outside this change.

## What grew

Baseline phase probes on Cove put a 100-file request into snapshotting at about
872 MiB private and its reporting peak near 1.66 GiB. At 3,000 files, snapshotting
reached about 3.06 GiB; historical report preparation about 2.79 GiB; parsing the
framed snapshot into a batch raised private memory from about 2.80 to 4.36 GiB;
and admission replay reached about 4.70 GiB. These are sampled phase observations,
not disjoint allocations to add together.

Historical reporting built and retained a marker store for the whole loaded
history. Ownership scanning also constructed per-change line-id indexes that
this query never used and copied inherited edit lists into the child. Those
costs explain much of the footprint at low file counts. Snapshot serialization,
framed-action parsing and replay added costs proportional to the newly stored
payload and tree.

The first direct-plan prototypes still crossed the cap. Ordinary numbered bases
have a log-only merge tail, so treating every nonempty tail as exceptional missed
the normal path and repeated snapshots. After correcting that, converting the
stored object's byte array to a `List UInt8` still caused a short allocation spike:
a diagnostic run rose from about 2.44 GiB before plan construction to 3.46 GiB
in `LandPacket.pack` and 3.77 GiB after admission. Merely encoding that Plan more
efficiently was too late. Those refused prototypes are diagnostic evidence,
not successful cap measurements.

## Implementation and proof boundary

`OwnStoreScan` borrows inherited edits while computing ownership metadata and
paths, avoids unused line-id indexes, and uses one historical object at a time.
Its `edges_eq`, `rows_eq`, `written_eq`, `prepare_eq`, `onTargets_eq` and `own_eq`
prove equality to the existing readers and ownership result. `SnapshotStoredB`
encodes with the existing verified byte-array codec and `FObjs.putB`;
`landResult_eq` proves the complete snapshot result equal to the old one.

`ReplyStoreScan.ready_eq` and `reply_eq` replace the retained historical marker
store with bounded scans, preserving the checked condition, fallbacks, reply,
actions and memo. `LandPacket.pack_eq` proves direct packet construction equal
to framing and parsing the original actions. Log-only merge-tail records and
messages keep their original order; object-appending tails and append-producing
callbacks retain the old path. Malformed records keep their old result.

`LandPacket.packet_after` and its `*_certified` lemmas prove that the optional
post-state is exactly extension by the actual batch. `TreeGuardPost.guard_eq`
uses that certificate to preserve the entire admission result and memo without
replay. `LandGuardPost.memoPlan_eq` proves unconditional full plan/memo equality
to `QueueBytes.memoPlan`, with the compiler equality installed at that actual
loaded-daemon entry. No speculative state survives this planning attempt or
bypasses the commit generation check.

`PackedPlan` keeps the object body in its stored byte array. `encode_eq` proves
its direct encoding identical to encoding the expanded old Plan, and `hint_eq`
preserves flagged text replies as well as JSON replies. `LandTransport.project`
reduces the candidate memo to the exact parent-owned wire context before its
`emit` writes the packed body. The ordinary successful child route never forces
the semantic Plan thunk or materializes the large object's byte list.
`LandTransport.encode_eq` proves complete transport equality, including policy
wrappers and memo contents; `ReplanPacketB.encode_eq` connects it to the original
packet codec.

The daemon's new encoder field includes a proof that its bytes equal encoding
its own planner. Its default is the canonical encoder, so other daemon
constructors remain covered. The loaded constructor supplies the specialized
encoder and `LandTransport.encode_eq`. `planInMemoBytes_eq` and
`daemonPlanBytes_eq` prove the IO adapter equal to the old capped transport.
The cap, failure handling, decoding and commit lane remain the same.

All **55 new lemmas** use only `propext`, `Classical.choice`, `Quot.sound` or a
subset. There are **no new axioms or state assumptions**. The internal state and
encoding certificates are proved, rather than supplied by a client. This patch
changes no existing theorem statement or Spec definition.

## Measurements

The full matrix and exact hashes are in
`coord/C27-R-land-memory-3000-evidence.json`. Both binaries use source head 1357;
copy histories are production 1180 and Cove 16896. Cove's saved flags are the
unmodified table for that exact log. Every final row uses the unchanged
3,222 MiB cap and completes the full ordinary loaded HTTP request with a clean
landing, native canonical decoder `mismatches 0`, and literally identical reply,
objects and log bytes to its baseline. Baseline 3,000-file runs use 8,192 MiB
only to obtain completed references.

| Files | Production before → after, GiB | Cove before → after, GiB |
|---:|---:|---:|
| 100 | 1.843 → 1.797 | 1.656 → 1.535 |
| 500 | 1.701 → 1.655 | 1.840 → 1.667 |
| 1,223 | 1.431 → 1.363 | 2.844 → 2.035 |
| 3,000 | 3.220 → 2.400 | 4.718 → 2.636 |

On Cove, the low-file footprint falls by about 123 MiB (7.3%). The additional
private footprint from 100 to 3,000 files falls from about 3,136 MiB to 1,127 MiB:
1.08 to 0.389 MiB per additional file over this particular workload, a 64%
reduction. These endpoint differences describe the measured controls, rather
than an asymptotic guarantee or a zero-file intercept.

Private means planner-child `Private_Clean + Private_Dirty`, sampled every
250 ms. Samples are lower bounds on instantaneous peaks; actual cap enforcement
is independent and remains enabled. Child RSS contains shared parent pages and
is recorded separately from parent RSS; neither is added to private memory.
The parent still holds its full loaded state and decodes the committed batch.
This result is not a claim that the loaded daemon as a whole fits under 1 GiB.

Counts are **total workspace files**. The 100/500/1,223-file requests are prefixes
of the same 1,223-file source, while 3,000 adds 1,777 distinct 100-line files.
Omitted base paths are deleted, so smaller requests also do more deletion work.
Consequently this is not a pure linear regression of file count, particularly
on production. The original itemsc Framework request remains unrecovered;
these are explicit deterministic representative controls, with immutable raw
request and seed hashes. Shared-host timings are observations.

## Gates

`PacketPlanCheck` keeps the original planner body under an independent symbol.
It checks complete plans, transport packets and memos across invalid bases,
invalid workspace trees, hot/history checks, both reply formats, flag hints,
log-only tails, malformed records and append-producing callbacks:
**594 comparisons, 126 malformed-record controls, zero mismatches**.

The exact-1357 statement comparison covers 9,703 existing theorem statements and
173 Spec definitions: zero changes, exact meaning, zero approved changes needed.
The older 1353 comparison had four approved upstream changes, not edits by this
patch. The evidence records native/default builds, the 55-lemma axiom audit,
`no_sorry_text 0`, unchanged TCB (94 entries, 114 files), board validation, four
normal and four hot integration suites, mapped conflict/retry tests, and the
small land/resolve tree-guard suites in daemon and one-shot modes.

The source-1357 control gate encountered two already-fixed refresh-refusal
regressions still listed as expected failures. Removing those two stale entries
allowed its mandatory runner to report **3 passed, 2 still failing as expected,
0 failed**; both scripts remain passing regressions. Main independently removed
those entries in 1367. The final refresh retains head 1384's allowlist, including
its new recreated-path refresh regression, rather than carrying an old list
forward. Merged-source gate results are recorded separately below.

## Final merged source

Full backup before refreshing 1357 → 1384; all 18 implementation/report paths
were retained byte for byte at refresh. The only edited path listed under
`also_changed` was the regression allowlist, whose upstream changes were
reviewed and retained. All implementation files, including `Mochid.lean`,
were unchanged by refresh.

Head 1384 with this patch passes native/default builds, all 55 standard-axiom
audits, the statement/Spec exact-meaning gate, text/TCB/board gates, four normal
and four hot integration suites, mapped conflict/retry and both small tree-guard
HTTP modes. The independent differential checker still reports 594 comparisons,
126 malformed controls and zero mismatches. The merged mandatory fuzzer reports
**4 passed, 2 still failing as expected, 0 failed**, retaining head's allowlist.

Both 3,000-file controls were rerun at the real 3,222 MiB cap on the frozen merged
binary. Sampled private peaks: production **2.432 GiB**, Cove **2.639 GiB**. Both completed cleanly with canonical decoder mismatches 0 and
full reply/objects/log bytes literally equal to the completed references.

Merged binary SHA256: `38cf61244dbcb5f4b170216d232c38701829279fab542f3faad46312de01677e`.

## Fresh-head shared-file reconciliation

The final refresh of the original workspace was refused because main had file
conflict F1634291 at `spec/Mochid.lean` (P5 1093, carried by 1389). A full
recursive diff against the pre-refresh backup confirmed that refusal preserved
the workspace. Source 1384 was not used to resolve this conflict. A uniquely
owned workspace, `s4p2-memory-head-review`, was created from actual head 1391.

Its current sides 1386/1387/1389 contain P3's request-local refresh reader,
the socket-activation CLI GET route, and P5's bounded reads. All three are
retained. `AttemptMemo.refresh_eq`, which holds for every callback without
additional premises, composes the wrapper with the bounded callback. No peer
pure function or statement is rewritten. The reviewed memory delta is added
to that combined file; all other own files are copied only onto verified
unchanged tools or genuinely absent paths, avoiding old-base inode placement.

The combined source passes native/default builds, all 55 standard-axiom audits,
unchanged old statements and Spec definitions, text/TCB/board gates, all four
normal and four hot integration suites, mapped conflict/retry, both small
tree-guard modes, and the 594-comparison checker with zero mismatches. The
mandatory fuzzer reports **4 passed, 3 expected, 0 failed**.
The remote suites use their documented `MOCHI_TEST_EXPORT=0` mode. The separate
empty-store mirror test passes with a Git tripwire. An initially selected
Git-backed mirror fixture stopped before export and is not counted as a pass.

Both 3,000-file ordinary loaded HTTP requests again complete cleanly at the
unchanged 3,222 MiB cap: production **2.407 GiB**, Cove **2.637 GiB**, sampled child-private peaks. Native canonical decoder mismatches 0;
full replies, objects and logs remain literally equal to the references. The
Cove result was retained across a missing-checker setup error and validated
after building the checker; its measured run was not repeated or fabricated.

Frozen combined binary SHA256: `01bbe4fcbc47e952c3fc9c6cae25ec26820d7d1557db2f10ab67cf960746fee5`.

## Final source 1401

The attempted file resolution was refused because main had closed F1634291
while the gates ran; no source was committed. The following refresh was also
refused because the old base1391 itself contained that conflict. Full backup and
recursive diff confirmed zero changes from the refusal. The supported new-head
route was used: `s4p2-memory-final`, created at actual head1401. Main already
contained exactly the peer integration that was gated above. Only the reviewed
memory delta and genuinely new own files were applied, with existing tools
verified unchanged. `Mochid.lean` is bit-identical to gated1391.

Current dependency builds,55standard-axiom audits,unchanged old theorem statements
and Spec definitions,text0,TCB/board,four normal and four hot suites,mapped retries,
both small tree-guard modes and594comparisons/126malformed/0mismatches all pass.
The main allowlist conflict selected an obsolete side: actual tests demonstrated
three XPASS cases (wsrm,recreated path,silent rename-back). Exact newer side1397
was retained, with all seven scripts still run and only the reproducing textgate
case expected. Mandatory runner: **6 passed,1 expected,0 failed**.
Other owners board files were preserved. Remote suites use MOCHI_TEST_EXPORT=0;
the no-Git mirror tripwire fixture passes.

Both final binary3,000-file HTTP requests complete cleanly under unchanged3222MiB:
production **2.400GiB**, Cove **2.637GiB**, sampled child-private. The independent canonical decoder reports0
mismatches; full replies,objects and logs are literally identical to references.
Binary SHA256 `127c3ab27d0c25b3637aab7ae94a22968eac5e87c50d141a47b3e0c46c41521d`.

## Publication head 1407

Created `s4p2-memory-publish` from current, conflict-free head1407 to avoid
resolving from an old conflicted base. Main independently closed both inherited
file conflicts. Retained current CLI changes, its additive client-plan helper,
and main's corrected allowlist. Applied only the reviewed memory delta and
new own files; existing tools were verified unchanged before applying ours.

The rebuilt daemon SHA256 is **bit-identical** to the fully gated and measured
1401 binary, `127c3ab27d0c25b3637aab7ae94a22968eac5e87c50d141a47b3e0c46c41521d`, so every daemon
runtime gate and both final cap-enforced copy measurements apply to this exact
artifact. Native/default builds, all55standard-axiom audits, text0, unchanged
TCB, board, and the mandatory fuzzer pass again on publication head. The runner
reports **6 passed,1 expected,0 failed**, with main's current list retained.
The only incoming source changes were the local CLI and an additive client-plan
helper; no existing statement or Spec definition is changed by our delta.
