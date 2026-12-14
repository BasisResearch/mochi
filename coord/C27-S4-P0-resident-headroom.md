The mapped parent has substantial margin below the decimal 1 GB bar. The
matched cold pair peaks at **953,408 → 844,128 kB**; the reverse-order stamped
repeat at **903,700 → 816,052 kB**. The final combined-head1031 binary peaks at
**879,200 kB** (900,300,800 bytes), including boot and all eleven requests.
Every cohort has **3,850 canonical comparisons, mismatches 0**.

Before this change, an own-process native graph walk found 113,336,592 bytes
of change-key metadata, 92,929,048 in the operation-reader root (including the
three dense arrays), 15,819,888 in ancestors, 97,769,400 reached through
snapshot/read closures, and 17,285,448 reached through the text closure's boot
record. The root visit order is in the JSON; these are unique reachable Lean
object capacities in that order, rather than an allocator census. File mappings
are separate: the cold control's boot has 526,556 kB anonymous heap and 283,616
kB resident object pages. The candidate has 372,364 and 280,672 kB respectively.
The reduction is in heap retention, with object pages still resident.

`Foot/RunColumns.lean` checks arithmetic runs in 1024-slot blocks, keeping an
exact dense block whenever the check fails. It preserves absent entries, zero
stamps, arbitrary naturals, duplicate IDs, unsupported operations and the old
fallback. Native census of the original Cove prefix's 3,832,600 slots per
column gives **91,982,472 → 29,307,736 bytes**, saving 62,674,736 bytes (68%).
The text and raw-object readers close over their required fields, releasing
the full boot record and its second log/dependency metadata. Neither status
cache policy nor the mapped/loaded selector changes.

The eleven new theorems include `NatBlock.expand_pack`, `RunColumn.read_pack`,
`runColumnRead_of`, `runColumnOp_of`, `runColumnStamp_of`,
`compactRunData_eq`, `mappedTextFields_eq`, `rawObjectFields_eq`, and
**`preparedRunData_eq`**. The latter equates the whole prepared value to the
existing constructor for arbitrary tables and optional text mappings, with
**no premises**. Only standard axioms are used. Existing successful-load,
store invariant, table certificates and filesystem/mapping TCB remain the
same; no new axiom, trusted function, or store bound is introduced.

The two isolated before/after passes use the same client and original Cove
objects/log, `--hot --footprint --plan-pool 1`, disk floor1G, and the same
current/legacy clients. Large cohorts hold `/tmp/mochi-footcheck.lock`.
The first pair builds tables; the second reuses identical stamped tables in
reverse order. The repeat predates main1027's exact boot-cache validation,
so its boot time is not a current boot-speed claim. All requests are timed
after readiness, including the same README edits and two landings.

| Request | Before seconds, cold/repeat | After seconds, cold/repeat | Mean ratio |
|---|---:|---:|---:|
| workspace-new current | 9.680/9.655 | 8.766/7.611 | 0.847 |
| initial status legacy | 11.272/10.331 | 10.324/9.399 | 0.913 |
| initial status compact | 0.316/1.695 | 0.342/0.380 | 0.359 |
| first README land current | 18.730/19.978 | 17.554/17.225 | 0.898 |
| post-land status legacy | 11.824/13.263 | 11.463/11.145 | 0.901 |
| post-land status compact | 2.850/2.705 | 1.362/1.405 | 0.498 |
| second README land legacy | 21.863/21.187 | 20.506/18.655 | 0.910 |
| second post-land status legacy | 19.823/13.667 | 13.051/12.271 | 0.756 |
| second post-land status compact | 2.182/1.398 | 1.303/1.322 | 0.733 |
| post-land workspace-new current | 6.992/10.710 | 8.950/7.783 | 0.945 |
| post-land workspace-new legacy | 6.918/9.709 | 6.860/8.120 | 0.901 |

All eleven two-pass mean ratios are below1; every reverse-order repeat row
is faster. The cold after-checkout row alone was 1.280x slower; it did not
reproduce (repeat10.710→7.783s). Both observations are retained above, without
dropping the outlier. These are finite copy trials, not a throughput claim.

The final head1031 validation includes main1026/1027/1030 changes, keeps their
TCB entries, and uses daemon `f7377c70b0ddb0df3fd928dfa76aecc37f85aa349141cda1280886de4855e466`
at `.lake/flat-prefix/resident-headroom/candidate-head1031/bin/mochid`.
All final request rows are within1.183x of the control-repeat times.
It runs the same eleven requests against the verified control-repeat store
and outputs; its full times and sampled memory are in the JSON. It is a
combined-head check, not an attribution of peer speed changes to this patch.
All comparisons check objects/log, three workspaces, reads/base, CLI outputs,
and canonical basis/tip bytes. The only normalization decodes the first URL
field, verifies each against its actual loopback server, and compares every
remaining encoded byte. The raw two URL-binding differences are preserved.

Fresh gates: 1259 native build jobs; 8361 existing
theorem statements and173 spec definitions unchanged, exact meaning check;
all added proofs use standard axioms; no_sorry_text0; ok: 80 entries, 98 files; four
integration suites in loaded-hot and mapped-hot modes (8/8),36 refresh checks,
24 typed-path checks and36,020 run-column edge checks all pass. The edge cases
include empty/partial/1024-boundary arrays, dense fallback and naturals above
machine-word size. The final source/binary hashes are frozen with the gates.
Loaded remains the default; gates retains read/status and default acceptance.

Before landing, refreshed again onto1035, retaining1033's loaded-reply change
and1034's cache-validation resolution. The daemon, Foot and Disk source hashes
are byte-identical to the measured1031 candidate. The incoming runtime change
is confined to Hot/ReplanReplyFast plus its new Hot/OwnSparse helper. Rebuilt
all modules and executables (1261 jobs), then passed the protected statement,
all-added-axiom, text, TCB and all eight integration checks again, plus36refresh
and24typed-path checks. The gated1035 daemon is
`30996e4ab36ab903621d9cc0770d17aec764f8a8d6b6cd25d4bb451b364f2299`
at `.lake/flat-prefix/resident-headroom/candidate-head1035/bin/mochid`.
The879200kB measurement belongs to f7377c70 above; the unchanged mapped source
hashes and separate fresh integration/statement gates are recorded explicitly.

Final refresh reached1039 and preserved1036's parallel U tower and new CLI.
Rebuilt all modules and executables (1279 jobs); unchanged protected statements
and spec definitions, all added axioms standard, text0, TCB80/98, all8 hot
integration runs plus36refresh and24typed checks pass again. The gated1039
daemon is `2a85f441a2e7b63be6c4d8aded2906d4d8d4d2cc0c93f46695ba98f10d5d8f76`
at `.lake/flat-prefix/resident-headroom/candidate-head1039/bin/mochid`.
The memory measurement remains explicitly f7377c70 on combined1031. The reader
representation, Foot and Disk sources are unchanged; incoming U routing is
retained. Mapped U parity is recorded on C27-R-land-on-conflicted-base and P0:
the actual opt-in daemon invokes planTableLand, so that follow-up is relevant
to default acceptance. This memory patch preserves the old land semantics.
