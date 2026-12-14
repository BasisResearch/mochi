# C27-R-land-size-third: reuse parsed statement markers

Owner: codex-s4p2. Follow-up to 1016; P7 retains fixed per-land setup,
itemsc ItemsC, P5 replanning, P6 footprint tables, and P3 mapped-state work.

## Cleanup first

Removed 213 obsolete paths only within my fourteen historical `.worker/c27-*`
task directories: 5,011,433,075 logical bytes. These were old replay stores,
executables, build caches and temporary snapshots. Retained source, reports,
P7's 699 account, the immutable 794/804 fixtures, request bytes, mochi936,
and the current comparison binary. The local deletion inventory is
`.worker/cleanup-after1016.json`; disk availability after deletion was 97 GB
(90% used). Other agents' files and processes were untouched.

## Ranking and selected cost

Software base 1021, integrated on fresh 1024 (no upstream Lean-source differences).
The data is the immutable archived production prefix 794, with all archived 804
objects preserved, and the previously reconstructed 795/base793 workload:
2,590 edits, 450 ordered reads, 1,523 files, absent graph/facts/policy metadata.
This is a reconstructed change-set replay, not the missing original RPC capture.
The small control changes two README lines at head 794, with no explicit reads.
All measurements use private loopback daemons on aws-dev; boot is excluded
from request timings, one child/request, generation 0, no replans.

Forced phase timings (ms; diagnostic components overlap the complete reply):

| Phase | Big | Small |
| --- | ---: | ---: |
| Declaration reads | 4,470 | 674 |
| Report | 847 | 393 |
| Snapshot and merge | 1,691 | 1,540 |
| Fields | 2,000 | 1,794 |
| P4 | 1,826 | 1,938 |
| Own dropped files | 679 | 668 |
| Report JSON | 308 | 315 |

The declaration reader remains the largest growing group. Its finer profile:
parser 2,730 ms, used-statement IDs 400 ms, used-span application 170 ms.
The first span preparation's 558 ms includes shared history grouping;
the next largest individual preparation is Mochid's 2,156-line serial, 153 ms.
The selected term is the used-statement file lookup in my existing declaration
cache. It reconstructs file order after the same files were just parsed.
The common whole-repository parser, general tree preparation, fields and P4
are retained. Timings from overlapping components are not summed into RPC cost.

A ByteArray-only candidate was rejected: statement ABBA 340.78 / 338.18 /
341.11 / 328.04 ms showed no reduction. Merely changing text representation
leaves the repeated order reconstruction. That candidate is private evidence only.

## Change and proof

`Mochi/Hot/DeclMarks.lean` records compact first-occurrence `:=` line-ID sets
while the existing parser streams a Lean file, then releases its text. Later
used statements query these sets. The same row list supplies declarations and
the lazy first-success path table. Non-Lean readers stay lazy. Marker sets,
not file texts or a second full state, survive parsing; no persistent cache is added.

`marks_contains`, `row_decls`, `row_path`, `row_read`, `lookup_eq`, `stmt_eq`,
`stmt_path_eq`, `decls_eq`, `reads_eq`, and `reads_eq_marks` prove the exact
existing scanner, first line occurrence, first successful duplicate path,
declarations, and complete ordered declaration reads. A false first duplicate
explicitly erases a later true marker. The proofs are unconditional for arbitrary
views, changes, span functions, failed reads, duplicate IDs and paths, and byte
contents. Only Lean's standard axioms are used; no new store invariant is assumed.
Existing definitions and theorem statements are unchanged. One import in
`DeclSkipVerts.lean` installs the proved compiler substitution before the actual
caller is compiled. Positive and baseline-negative linked-call checks verify it;
the previous ranked-span path remains linked.

## Validation and measurements

Final results are recorded in `C27-R-land-size-third-evidence.json` below.

Same-snapshot complete-reader ABBA: old 4.902 s, new 3.950 s, new 4.254 s,
old 6.563 s; all 2,336 ordered pairs and checksum 3,487,444,660 identical.
The last old run drifted substantially; the first pair is 19.4% faster, without
claiming the entire ABBA mean difference as isolated improvement.

Complete loaded RPCs (boot excluded):

| Run | Plan (s) | HTTP (s) | Child CPU (s) | Peak parent (GiB) |
| --- | ---: | ---: | ---: | ---: |
| before-big | 21.219 | 22.737 | 19.94 | 4.460 |
| after-big | 20.888 | 22.594 | 19.57 | 4.458 |
| after-big-repeat | 19.070 | 20.817 | 17.81 | 4.474 |
| before-big-repeat | 23.375 | 25.306 | 20.44 | 4.469 |
| before-small | 15.709 | 17.258 | 13.17 | 4.471 |
| after-small | 14.464 | 16.166 | 12.83 | 4.470 |

All four big replies are the identical 19,317 bytes, and both small replies
the identical 463 bytes. Complete object and log files are also identical
within each workload. Every run privately lands clean 795; all four large
runs verify the original 450 ordered reads, all 2,590 edits and their texts.
All are single-attempt generation-0 plans on isolated copies; four final
request journal lines explicitly record zero replans. Two journal captures
end after the sole attempt line; the receipts and complete stores still match.
Boots are recorded separately. VmHWM measures each process; fork-shared RSS
is not summed. Parent peaks remain 4.46–4.47 GiB, and the maximum individual
process remains about 4.77 GiB. No memory reduction is claimed.

The small control also ran faster, demonstrating host drift. The first big
pair removes 331 ms of planning and 370 ms of child CPU; expect roughly the
400 ms repeated lookup less marker construction on a comparable large Lean
landing. The entire 2.3 s difference between ABBA planning means is not
attributed to this patch. These copy timings do not remeasure production's
reported 17.3 s. Remaining parser/fields/P4 work is unchanged.

An additional isolated check on the final integration source confirms
statement lookup 388.986/500.018 ms versus 0.910/0.419 ms using the parsed
markers. Parser-only was 3.856 s; parser plus markers was 3.551 s in that
pair, without attributing the negative setup difference to the change.
That run's complete-reader ABBA was 5.809/5.756/5.846/7.867 s, all ordered
outputs equal; the first pair improves only 0.9%, demonstrating why the larger
initial reader/whole-RPC differences are qualified. The lookup itself no
longer reconstructs those files. 112,995 native cases pass, including lazy
non-Lean paths, failed first reads, empty first-success files, and both orders
of duplicate IDs with/without a marker.

All six generated replay stores have been removed after full verification;
wire replies, journal/samples, checksums, store manifests and immutable seeds
are retained. No obsolete replay-store accumulation is required for the evidence.

Proof audit PASS: 8,361 existing theorem statements and 173 Spec definitions,
`meaning_exact: true`, no changed statements/definitions/meanings or approvals,
exactly the ten expected new lemmas. Each new proof reports only `propext`,
`Classical.choice`, and `Quot.sound`; `no_sorry_text: 0`. TCB inventory is the
head's 80 entries/98 files, with zero own entry growth. The final native daemon
is byte-identical to the measured candidate (SHA256
`77bc8029ef1622abd2ee57c3108df74dcc94c1ccbc529c7513331d5c281e013c`),
12,154,584 bytes, 3,056 bytes larger than the matched control. No daemon-shell
source or old runtime function body changed.

Native/default builds and all gates PASS: theorem/Spec meanings, ten standard-axiom
proofs, text, TCB, board, linked marker and prior-span callers, remote/retry/limits/
crash in both ordinary and hot modes, and 112,995 native cases. Crash testing:
60 edits, 68 attempts, 17 daemon kills, six quiet-point checks; every acknowledged
landing present exactly once. All 1,354 Lean source hashes stayed unchanged
through final profiling, native linking and gates. Ready to land from fresh
integration head 1024; board claim 1023 was clean.
