# Big-land declaration statement reads

On the private production copy, big-land planning improves from **27.20 to
20.76 seconds** across reversed pairs, **23.7% faster**. The largest measured
term that grows with this change is statement-line lookup for used declarations:
**6,443 to 448 ms**, a **14.4×** improvement. The complete replies, store files
and guarded diagnostic Plans remain identical.

| Work | Before | After |
| --- | ---: | ---: |
| Parse 18,706 declarations | 2,049 ms | 2,086 ms |
| Find 33 written declarations | 5 ms | 6 ms |
| Find 91 used declarations across 60 paths | 20 ms | 18 ms |
| Written declaration spans | 509 ms | 570 ms |
| Used declaration statement ids | 6,443 ms | 448 ms |
| Used declaration spans | 498 ms | 486 ms |

`linesOfV` enumerates the tree and renders the file for each used theorem;
`stmtIds` then searches a linked line list for each statement line. New
`Hot/DeclLinesCached` builds one lazy path index and one line-id map per file
that a used theorem actually requests. Repeated declarations share the result.
Duplicate paths retain the first successful rendering, including when an
earlier duplicate fails; duplicate line ids retain their first value. The
existing `stmtIds.hasColEq` byte scanner is reused unchanged.

`lookup_eq`, `lineMap_eq`, `stmt_eq`, and `reads_eq` prove equality to the old
lookup, statement ids and complete ordered declaration-read list, including
multiplicity. `declReadsIndexed_eq_cached` installs the equality before the
current reader is compiled. There are no uniqueness, tree-validity, causal,
cache-validity or caller assumptions. Existing theorem statements and Spec
sources remain unchanged; no new axiom, native decision, external primitive,
acceptance rule or commit-lane change is introduced. One import in
`DeclSkipVerts` wires the implementation. P7's fixed-cost work is preserved.

The data is immutable private production prefix 794, using the source 804
archive and corrected change 795 reconstruction: base 793, 450 ordered reads
and 2,590 edits. Its request hash matches the published source 882 fixture.
Original facts, policy and header graph metadata were not retained; this is
an explicit-read reconstruction. The small control appends two README lines
at head 794 with no explicit reads. Every arm uses a fresh copy, one client,
one child and no replan, and creates a fresh clean change 795. Boot is excluded.
Historical 17.701/10.935-second timings do not reproduce on this host; the
comparison uses this run's same-source before/after controls.

Big-arm ABBA plan means are 27.201 to 20.758 seconds, and full HTTP means
28.392 to 21.877 seconds. Individual plan arms are 26.104/28.298 before and
21.585/19.931 after. All six big/small RPCs have byte-identical complete
replies, objects and logs by workload. All 450 ordered reads and 2,590 edit/text
payloads match the original, excluding only the deliberate intent retag. Three
complete 259,184-byte guarded native Plans also match exactly.

Small-plan controls are 15.033 to 15.735 seconds, and HTTP 16.150 to 17.034
seconds. No small-land speedup is claimed. Peak individual process RSS is
4,989,192 to 5,000,220 KiB (4.758 to 4.769 GiB); parent maxima are 4,679,280 to
4,678,388 KiB. RSS includes the loaded state and fork-shared pages; the values
are per process and are never summed. All private test daemons were reaped.

Fresh head 995 preserves P7's BuiltRootsStream/LandHB changes and its TCB
inventory. The exact final binary accepts the big and small controls with
identical replies and stores. Its first big plan is 26.597 seconds and small
17.361 seconds. An adjacent unchanged baseline then takes 33.464 seconds for
the big plan, versus 22.591 seconds for the final merged binary. Boot also
slows from the earlier 37–44 seconds to 49–54 seconds. All samples are retained;
the isolated ABBA means above remain the primary comparison. All ten corrected
big/small full RPCs are clean and exact, with zero mismatches.

Final gates pass: explicit native/default builds; all 8,266 existing theorem
statements and 173 Spec definitions unchanged, meaning_exact true (213
informational dependency fingerprints, no approved changes); all five new
lemmas use only propext, Classical.choice and Quot.sound; no_sorry_text 0;
TCB check 77 entries/95 files with no inventory growth from this patch; board
and linked-caller checks; four ordinary plus four hot integration suites;
12,800 native edge cases with zero mismatches. The ordinary crash run keeps
all 60 edits exactly once across 64 attempts and six daemon kills. The linked
caller check rejects the frozen baseline as expected. All 713 Lean source
files stay unchanged through the final build, gates and copy replays.

The Linux binary is `.worker/c27-land-size/mochid.head995`, 12,019,280 bytes,
SHA256 `fea9cc9332926710c6c41dae0b871e9838cf6081a9df3b4639f361d310ecb91f`.
This report, proof, wiring, board item and diagnostics land together from 995.

The phase driver forces current preparation/memo components and uses the
existing proved-equal boot loader. Setup is separate. Its final legacy guard
is unshared, so its time is not added to the actual RPC headline. Attached
CPU sampling captured only the parent and is not used as planner evidence;
attribution uses forced native phases. Reproduction is in
[the diagnostic README](../tools/diag/c27-land-size/README.md); full hashes,
samples and gates are in [the evidence JSON](C27-R-land-size-evidence.json).
