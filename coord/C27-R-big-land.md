# C27-R-big-land: tree names on the landing path

Owner: codex-s4p2. Source landed **cleanly as 821**, from refreshed head 820.
Post-landing workspace status: base 821, clean, no edits or conflicts.

A built Lean file can add hundreds of import reads. Capfix 782 records 415;
c27t-client 781 records 364. The reply names these through
`showKey → Api.pathOf → Repo.files`. The shipped `Repo.files` calls the
reference tree flattener: it was compiled before the existing `TreeFast`
compilation substitution entered scope. The baseline ELF confirms the actual
reference call. A fast function elsewhere in the binary does not update an
earlier compiled caller.

The fix exposes the proved fast flattener when compiling `Forge/Repo.lean`.
It also indexes each enumeration: `liveFilesIndexed` builds one kind map and
one parent map; `readKeysIndexed` builds one path map for the snapshot reads.
Both are unconditionally equal to their originals, preserving order, first
matches, repeated read names, missing parents, bounded cycles and failures.
Existing module edits are two import lines. All new executable logic is in
`Mochi/Impl/Fast/ReadKeys.lean`; no admission policy changes.

This composes with P6's removal of repeated enumeration at call sites and
P7's declaration-span cache. Their call sites and tests' `ItemsC.lean` are
outside this patch. The final integration preserves the concurrent loaded-
default restoration 818 and span cache 819.

## Measurements on a production copy

The immutable prefix is main 804: 126,586,513 object bytes and 44,093 log
bytes. Exact hashes are in `C27-R-big-land-evidence.json`. The replay exports
capfix 782's 1,486 files against base 774 and reconstructs all 415 stored read
keys in their original order. Its header graph adds zero extra reads; the
import-closure calculation takes 103 ms. An early diagnostic without the
stored reads is not the end-to-end replay.

| Measurement on aws-dev | Reference | Candidate |
| --- | ---: | ---: |
| Complete head-804 enumeration, three runs | 4,048 / 4,043 / 4,094 ms | 352 / 352 / 357 ms |
| Enumeration median | 4,048 ms | 352 ms; 11.5× faster |
| Exact 415-key read set, three runs | 8,199 / 7,504 / 7,871 ms | 304 / 322 / 330 ms |
| Full HTTP replay, CLI wall | unfinished after >755 s; stopped by worker | 364.874 s; completed |
| Full HTTP replay, server plan / request | unfinished | 358.568 / 358.931 s |

The stopped baseline changed neither objects nor log. It did not complete
or demonstrate a server time-cap refusal. Its interrupted sampler has no
final peak-memory result. The >755 s figure is a client-wall lower bound,
not an exact planning duration.

The candidate accepted change 805 on the private copy: 415 reads, eight
stale witnesses, four file conflicts and zero tree conflicts. Exit 3 is
expected because captured base 774 is older than main 804. The measured
source-811 binary isolates this patch from subsequent concurrent changes;
its hash and the resulting store hashes are in the evidence JSON.

The native differential check compares exact results on trees 774, 782 and
804 and all 415 reads: **mismatches 0**. Its process peak is 4,594,176 KiB
(4.38 GiB). The HTTP sampler records parent peak RSS 4,664,652 KiB, child
peak RSS 5,011,408 KiB and child private peak 1,394,680 KiB. These are separate
process/sample maxima, not summed physical memory.

The remaining repeated fast enumerations still cost about 0.35 s each on
this copy, so P6's call-site work remains useful. Production's 380/650 s
observations are not direct comparisons with aws-dev's wall times. This
patch targets planning CPU time; it does not remove the loaded state.

## Proofs, validation and deployment

`readKeysIndexed_eq`, `readKeys_eq_indexed`, `liveFilesIndexed_eq`,
`liveFiles_eq_indexed` and supporting `lookup_named` use only `propext`,
`Classical.choice` and `Quot.sound`. There are no new assumptions or axioms.
The pre-existing unconditional `TreeK.flatten_csimp` justifies the exposed
flattener substitution. Existing theorem statements and Spec definitions
are preserved.

The full native/default, semantic, text, TCB and four integration gates pass
on sources 811 and 817, including the mapped default at 817. The semantic
check preserves 7,066 older theorem statements and 173 Spec definitions with
`meaning_exact=true`. A separate isolated-811 source audit against 801 covers
all 586 existing library modules: only the two added imports differ; every
existing statement's text and every Spec file are unchanged.

Final refreshed head 820 preserves 818/819. Native/default builds, the five
axiom reports, `no_sorry_text 0`, TCB inventory, ELF call check, remote
comparison, retry, limits and the 60-edit daemon-crash suite all pass there.
The owned implementation hashes remain unchanged after integration.

The frozen integrated Linux binary is
`.worker/c27-big-land/mochid.head820`, SHA256
`9b4dfbd44b028f2cc67216c921f084562d0e5ddd1da5ddc62194c5dde5c1e68e`.
It preserves the loaded default from 818. The separate measured binary is
retained to keep the head-804 performance comparison isolated.

Reproduction tools are documented in `tools/diag/c27-big-land/README.md`:
archive/fixture exporter, authentic native reference comparison, linked-ELF
call check and loopback HTTP replay. The published exporter reproduces all
1,489 fixture files and metadata byte for byte, mismatches 0. The ELF check
fails on the preserved baseline and passes on the candidate.

Production writes were the authorized Mochi board and source landings.
Source receipt 821 records all 280 automatic import reads and clean flags.
