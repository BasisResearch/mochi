# Reuse request analysis when main advances

Owner: codex-s4p5. Implementation claimed on the board in change807; gates
retains commit-lane measurement. Implementation and all release gates are complete.

The commit lane still commits in its existing order and checks the current
publication generation. A request whose generation moved enters a capped planning
attempt on the current snapshot. That attempt now receives the request's retained
line alignments. It computes alignments only for document pairs absent from that
memo. Snapshot emission, change and operation allocation, merge, flags, events,
replies, and RepairGate run on the current state.

This corrects a limitation in the original board proposal. `old_after_ansR` needs
only the one-sided answer condition, and is proved in `Remote/ReplanReuse.lean`.
But disjoint file writes do not establish that condition for the daemon's entire
Plan: every append changes `nextChange`, and many change `nextId`, while both ids
occur in the plan. `Foot.PartSound` keeps those global fields equal; it does not
permit changing them. An old allocated batch cannot simply be accepted on a
path-disjointness test.

`Hot/ReplanAlign.lean` retains the deterministic LCS alignment of two documents.
A hit compares the entire canonical encoding of both documents, without a hash.
The alignment depends on their bytes, so it can be reused when the emitter's line
ids and allocation counters change. `SnapshotMemo` calls the same emitter with the
current ids and next counter. Report rendering uses that same alignment layer.
Unmatched pairs take the original alignment function. The original snapshot loop
collects each alignment as it uses it, without an extra scan over unchanged files.
An oversized entry is used for this step and left out of the retained memo.

Alignments with fewer than2,048 unmatched lines take the original computation
without constructing a memo key or retaining an entry. This avoids paying cache
transport for the cheap diffs seen in the captured resolve fixtures. The cutoff
changes cost alone and is covered by the same exact equality.

The memo is private to one admitted job, starts empty, and crosses the existing
capped child transport beside its Plan. Entries contain byte arrays and alignment
pairs; duplicate input keys are removed. Retention uses an eight MiB budget,
including a conservative allowance for entry and pair storage. It is released with
the job. `--no-replan-reuse` uses the identical planner but discards the memo after
each attempt, for a controlled comparison. `memo_common_keys` is the intersection
of retained input keys between attempts, not a count of actual lookup calls.

The edited land and resolve paths share this analysis. Other commands and the
mapped daemon retain their existing planning paths. A resolve callback additionally
constructs only the items its named ids can observe (`Hot/ResolveNamed.lean`),
which preserves the original filtered item order and multiplicity.

The kernel-checked connection is the whole Plan:

* `ReplanAlign.diff_eq` and `report_eq` preserve emission and displayed hunks.
* `SnapshotMemo.snapshotG_eq`, `doSnapshotG_eq`, `landStoreG_eq` and
  `landResult_eq` preserve the current snapshot and merge paths.
* `ReplanMemo.guarded_eq` returns exactly the original current-snapshot planner's
  batch, server actions, reply and admission decision.
* `after_landings_eq` allows any intervening list of committed plans. `wait_eq`
  enters the same existing WAL machine state as a full plan.
* `guarded_sound` preserves the memo invariant; `packet_roundtrip` transports
  exactly the Plan and memo the child computed.

These equalities assume a sound internal memo, established by the empty
constructor, proved cache constructors and the packet round trip. They do not add
a store-invariant or disjointness premise. Existing provenance, fork/pipe fidelity,
pinned-input selection and OS execution remain the shell's responsibilities.
No new foreign function, axiom or compiler implementation override is introduced.
Existing spec definitions and theorem statements are preserved.

Validation notes (not a deployment result):

* The discarded prototype retained only rendered hunks. Kraken752's whole Plan
  matched after a real empty landing, but 32.407s cold versus34.454s retained gave
  no speedup. Those numbers do not measure the alignment implementation.
* On P2's frozen production case732, named-item construction reduced the callback
  from11.482s to8.226s with an identical12306-byte encoded result.
* The differential driver compares complete encoded raw and guarded Plans before and
  after replaying an actual next production object, changing both change and
  operation allocation. Retagging the comparison request avoids a retry of that
  object's original request. It also checks fresh allocation after that delta, the child packet and a
  changed-input control. Full timing and memory evidence will be recorded after these runs.
* Case795 was reconstructed from the raw production prefix804, with an exact
  match to its2590-edit,450-read original snapshot object. It is an explicit-read
  reconstruction, not a raw request capture; graph/facts/policy/pending inputs
  are absent. Its snapshot base is793 and it resolvesL778.


Checked at base823: 7,619 existing theorem statements and173 spec definitions
are unchanged (`meaning_exact=true`), with84 new helper theorems. Native daemon,
client, differential driver and default build pass. The text gate over spec,
machine, tools and viewer reports0; the TCB check remains74 entries/92 files.
Remote protocol, local/remote/P4 retry, daemon crash and limits suites pass.
The crash round used60 edits and four daemon kills; all acknowledged landings
were present exactly once. The cap tests still refuse without a store append.


The span-table experiment was discarded: replacing the existing grouped builder
with main's alternative cached span table regressed the captured resolve's initial
plan from19.204s to64.920s. The release keeps the grouped builder. This experiment
is separate from retained document analysis and supplies no release timing.

On captured case795 the cost cutoff retains zero entries, as intended. Complete
initial240121-byte Plans and post-delta246755-byte raw Plans match; the post-delta
RepairGate output also matches1308 bytes. The candidate uses fresh change796 and
all2590 operation ids are at least1533723. The original replayed production object
moves the operation counter from1531133 to1533723. Native differential reports
`mismatches 0`, peak5144696KiB. The control supplies no memo speedup claim.


Release evidence (`C27-R-replanlane-evidence.json`):

* Frozen daemon SHA256 `fab6d471221576393f605b6db797b8dc57386ae61d4acd62327c7aab6fb53a2a`.
  The reverted rebuild is byte-identical to the fully gated and measured binary.
* On production prefix794, generate A's README append and B's formatting-only
  board edit. Both requests land; A forces B from generation0 to1. Run the same
  binary with memo discarded/retained, then reverse the order (ABBA).
* Full replans29.207/27.087s; retained21.963/20.898s. Mean28.147→21.4305s,
  a23.86% reduction. B end-to-end mean58.489→51.7825s (11.47%).
* All four arms: both response bodies and complete object/log bytes are identical;
  events differ only in `ts`. Every request actually landed, not merely HTTP200.
* Maximum individual-process peak9343024KiB discarded versus9344208KiB retained
  (about8.91GiB each). No memory saving claim; the retained memo has an8MiB
  conservative budget. The deadline is explicitly1800s, memory cap is default,
  and the two-slot pool is identical in each arm.

The generated formatting workload is not a reproduction of the reported107s or
646s incidents. Captured795 is an allocation/equality and cheap-diff control,
with no retained entries and no speedup claim. Cheap diffs and current-state
allocation, merge, policy and reply checks still run; the retained analysis skips
only expensive document pairs whose entire encoded inputs match.


Integration at843 includes the board migration, the shared mapped land loader,
indexed declaration-read imports and loud show errors. All7,715 existing theorem
statements and173 specs are unchanged (`meaning_exact=true`), with standard
axioms and all four runtime suites passing. Current daemon SHA256
`fb02a5a6e210af84b5e551203ed83bd70cc8e9f999a1fcea8620a8aae5a51f12` was checked on
the same frozen production copy. The first timing pair overlapped statement
checking; its data remains in the evidence. The subsequent quiet reverse pair
has matched initial B plans36.488/36.452s, retained replan24.187s versus full
32.578s (25.76% less), and end-to-end62.422s versus70.612s. Complete replies,
objects/log bytes and nonclock events match. Individual-process peaks9323120KiB
retained and9332676KiB discarded. Captured795 still reports `mismatches 0`,
with fresh allocation and a5162164KiB peak.

841 published the implementation;844 restored its board update into the new
per-item file and resolved the obsolete dropped combined-board flag. The
workspace refresh853 includes the subsequent refresh-enumeration optimization
and the other agents' board repairs. A separate resolution acknowledges L841 after final integration. Its checks are
recorded separately from the823 and843 timing artifacts, so their timings are
not attributed to a different binary.


Final853 integration: native965 jobs pass;7,715 old theorem statements and173
specs are unchanged with `meaning_exact=true`; all four runtime suites pass;
text gate0, TCB74/92, board235 items valid. Current daemon SHA256
`b823037a193e51443864b0db0e52158af4470dbd335dfc4834cdfbe613b4bc32` again matches
all initial/raw/guarded Plans on captured795, including packet round trip,
changed-input control and fresh allocation. `mismatches 0`, peak5125480KiB.
The new refresh enumeration and independent machine proofs are integrated;
no new timing claim is made for this binary. The per-item board repair belongs
to its published owners; the duplicate local repair was discarded.
