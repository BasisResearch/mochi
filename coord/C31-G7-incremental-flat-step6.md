# Incremental head flattenability with retained live links

A checked positive head cache now advances persistent live links with only the
newly landed line operations. Accepted updates neither refold the historical
line graph nor rebuild or traverse the old live document. The cache serves the
actual merged head, independently of `headIs`; historical `FlatSaved` tables
remain a separate view with their existing certificates and interface.

Each file carries causal creator tips covering its old landed writers. A child
that sees those tips can update that file even when another concurrent landing
changed an unrelated file. Checked splices accept adjacent live insertions and
causal deletions. A refused update discards that file's positive cache and uses
the original growth checker. Cold negative results retain its existing memo;
they do not incur an additional batch flatten. On a cold positive result,
`growthDocIds_current` recovers the document from the already checked rank/order
without a second batch flatten. Seeding starts after the first landing, so an
initial import does not allocate link caches for untouched files. Root/tree
checks retain the existing path.

`FState.head_land_lines_any` proves the real landing's head frame for linear and
merged histories. `headLinksCandidate_ok` connects checked link updates to the
batch flatten, using the existing `Inv` and per-file tip certificate.
`headLinksPrepare_ok` preserves all cached files while touching only written
keys. Each new `HeadLinks` entry contains only live links and natural-number tips,
with no stored `FState`, environment, or historical graph. Existing fallback
memos remain separate and can retain their source graph.

Arbitrary accepted store bytes need not satisfy `Inv`. Replay therefore checks
fresh edit IDs, no duplicate edit IDs, and registered dependencies at submit.
These checks scan only the new change; they do not validate old history again.
`DocReach.submit` and `.land` derive the erased invariant/reference-run witness
from these checks and the existing simulation theorems. A failed check clears
the new cache and permanently keeps the original replay path. It adds no error
and rejects no previously accepted input.

`loadRowsLinksB_eq`, `loadRowsLinksB_shared_eq`, and `loadRowsLinksB_anc_eq`
preserve the complete old loader result on **all bytes**, ancestor modes, and
errors. The initialized helper establishes its own cache invariants; callers
receive no new health or cache-provenance assumption. Three direct compiler
equalities wire the actual `loadRowsSharedB`, `loadRowsTreeB`, and
`loadRowsAncB` entry points. The original definitions and theorem statements
remain unchanged. This is an incremental positive path with checked fallbacks,
not a claim that arbitrary concurrent or malformed histories never rebuild.

At source base1314: native 1388/default 623 pass; exact meanings of all 9,468 old
theorems and 173 spec definitions are unchanged, without approved exceptions.
Every old Lean source is byte-identical except the single new import in
`Remote/BootRowsOnce`. All 66 new theorem axiom checks use only propext,
Classical.choice and Quot.sound. `no_sorry_text` reports 0; TCB remains 94 entries
and 113 files, with no new binding or trusted entry.

All eleven loaded/mapped runtime suites pass on the final binary on their first
run. Private shell fixture copies change only their absolute root and reserved
ephemeral port; all original assertions and source files remain unchanged.

The native differential test compares every replay-state field, full flag rows
and errors in 3,496 cases: healthy linear/forked histories, unrelated concurrent
changes, refused contexts, reused IDs, duplicate IDs, missing dependencies,
duplicate changes, broken objects and torn records. It observes 24,291 replay
steps, 3,149 admitted updates, 2,962 refusals, 3,138 admissions despite unrelated
frontier changes, 11 linear-head admissions, 3 unhealthy falloffs, and 0 bad cache certificates; mismatches 0.
The existing 26,255-case growth differential regression also passes.

Actual-daemon comparisons use fresh private reflinks and both shared memory
locks. Production has 1,175 landings and `headIs=none`; Cove has 16,894 landings
and a linear head. The insert fixture encodes 5,000 initial lines, a real fork,
and 200 fresh causal insertions (203 landings). There are eight successful
loaded arms: production ABBA, Cove AB, and fixture AB. All complete wire bytes,
headers, saved flag bytes, and raw source/copy hashes match; mismatches 0.

| Store and phase | Control → candidate | Peak daemon VmHWM, control → candidate |
| --- | --- | --- |
| Production, certified replay median | 40.554 → 39.357 s | 5,851,032 → 5,798,704 KiB |
| Cove, first-use flags | 108.487 → 41.699 s | 9,645,788 → 9,327,376 KiB |
| Forked fresh inserts, first-use flags | 523 → 62 ms | 41,992 → 43,968 KiB |

Production complete boot medians are 43.348 → 42.012 s: a small change, not a
large aggregate boot-speed claim. Cove complete requests are 117.983 → 51.147 s
(2.31×); the flags phase is 2.60× faster. Its candidate plain boot replay takes
39.338 s, close to the 41.699 s flags replay. This suggests that constructing the
full replay state now dominates that first-use path; it is an inference from
phase timings, not a new per-function profile. Cove boot itself does not use
this flags optimization, so its timing variation is not attributed to it.
These are loaded-oracle peaks, including an 8.90 GiB Cove peak, not a claim
that the overall mapped-memory target has been reached.

A raw-only mapped production conflicts request hits the existing memory cap in
both binaries. The complete 114-byte error reply, headers, cache presence and
raw hashes match. An extra control invocation with `--land-mem-mb 16384` also
returned that error; it does not establish that the relevant child limit
changed. A successful large mapped request is **not established** here. The
ordinary default mapped runtime suites pass; live limits are unchanged.

A separate read-only metadata diagnostic executes the exact submit guard fields
without line graphs: production's 1,175 submissions/1,680,180 edits and Cove's
16,894 submissions/3,832,599 edits both have zero refusals. Thus these store
measurements exercise admission rather than permanently taking the unhealthy
fallback. Source hashes remain unchanged.

The ordinary boot replay bound, persistence/stamp/table formats, Gates's writer
and local reader, and the text-index writer are unchanged. Full details and raw
results are in [the evidence](C31-G7-incremental-flat-step6-evidence.json).

Original base1314 candidate: `/tmp/flat-p5-links-c1314-candidate-bin/mochid`,13,259,656 bytes,
SHA256 `9423b5c93a718db8bbcbd61439eb1170f8e790336b2fa7a4977c222eeeb6b04b`.
The same-base control is `/tmp/flat-p5-head1314-control-bin/mochid`,13,220,896 bytes,
SHA256 `e2f94c1c43a84eb81d5ed8fd4c4a5b5cad572bdea1dd5f46ce6483a0f6bf6272`.
New code lives in `HeadDoc`, `DocHealth`, `HeadLinks`, `GrowthDoc` and
`BootFlatLinks`.
`CheckLinks.lean`, `HeadSeed.lean`, `check-native.py --links` and `compare.py`
provide the native/actual-daemon diagnostics. The comparison driver takes both
shared memory locks nonblocking, retains neither while waiting, uses private
reflink copies and compares complete replies, headers, saved flags and raw
store hashes.


Landing1349 was accepted with only read-stale flags from itemsc1335's refresh fix,
without conflicts. A full copy-on-write workspace backup preceded refresh1351;
all15 owned paths were verified byte-identical afterward. No source edit was
lost. The five implementation modules and all diagnostic code remain unchanged.

At1351, native1428/default690 pass; all9691 old theorem statements and173 spec
definitions have exact unchanged meanings, with no exceptions. All66 theorem
dependencies remain standard-only, no_sorry_text0, TCB94entries/114files (one
incoming peer file; no P5 addition), eleven runtime suites,3496 replay cases and
26255 growth cases pass. A same-base control removes only the compiler-entry
import from BootRowsOnce; no definition or theorem is altered in that private
control. Six further successful daemon arms compare production, Cove and the
insert fixture: full wire bytes, headers, saved flags and raw hashes match.

The1351 production pair boots61.430 ->50.231s; Cove requests140.503 ->76.776s,
with flags128.389 ->61.075s. The fixture's flags are882 ->82ms. These are
post-refresh compatibility pairs under a different host load, not replacements
for the original1314 ABBA or a claim about unrelated incoming changes.

Latest tested1351 daemon: `/tmp/flat-p5-links1351-candidate-bin/mochid`,13,429,400
bytes, SHA256 `bd9e069baf07446fa3d6585a87d8de183d8ffe77158ac7e052025f4d7ded2ec9`.
Its control is `/tmp/flat-p5-links1351-control-bin/mochid`,13,390,648bytes,
SHA256 `8c36094de184eb3007a8b37fcef7b8cf26c8f9e407b0a0fbc408788931b4f9be`.
The current authoritative flag report shows own flag L1349 closed by1352.
The attempted local resolve committed no change; no further resolve is needed.
The other open landing flags belong to other work and were left untouched.
