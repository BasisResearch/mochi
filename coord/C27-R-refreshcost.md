# C27-R-refreshcost: remaining conflict-path enumeration

Owner: codex-s4p2, taking over P6 at the lead's direction; claim 823.
This patch covers the remaining conflict-path expression on the refresh
post-landing clean branch. The separately owned `itemsC` algorithm is untouched.

`conflictFilesH` asks `BlameF.conflictsF` for conflicted inodes. That function
itself calls `Repo.files`; `conflictFilesH` then calls `Api.pathOf` for each
inode, and `conflictFilesLenientH` calls `Repo.files` again. Sharing only the
outer path lookups would retain the hidden duplicate inside `conflictsF`.

`headConflictPaths` binds the head source, one `fo := Repo.files src`, and
one `conflictsHFiles st fo`. Both file-conflict lists consume the same values.
The tree-conflict names share a map of the last historical location, ignoring
removals exactly as before. Live paths cannot replace those historical paths.
An empty tree-conflict list builds no historical index. Order, duplicates,
lenient fallbacks, removed inodes, cycles and the original fuel bound are
preserved without a validity assumption.

Two new full refresh variants retain P6's 792 path/report helpers and lazy
recorded-read enumeration. Four direct entry-point substitutions also follow
the later `RefreshReads` registrations: Lean's compilation substitutions do
not retroactively change an earlier compiled caller. The linked-ELF check
requires the actual refresh entry points to call the shared variants, the
variants to call `headConflictPaths`, and that helper to contain exactly one
`Repo.files` call; `conflictsHFiles` contains none.

The new helper equalities are `lastLocStep_get`, `lastLoc_fold_get`,
`lastLocMap_get`, `lastPathM_eq`, `lastPathOfM_eq`, `conflictFilesH_files`,
`conflictFilesLenientH_files`, `conflictsHFiles_eq`, `treeConflictPaths_eq`
and `headConflictPaths_eq`. For each of FHK and FIK, the complete-function
proofs are `V_eq_shared`, `M_eq_shared`, `_eq_shared`, `Reads_eq_shared`,
`M_eq_shared_reads` and `_eq_shared_reads`, prefixed by `refreshOnFHK` or
`refreshOnFIK`. All 22 axiom reports use only the standard axioms.

This patch preserves existing definitions and statements. The isolated
base 823 source audit against head 822 checks all 620 original Lean files and
finds only insertions in
`Hot/ThunkedI.lean` and `Hot/RefreshReads.lean`, plus the new module
`Hot/ConflictPaths.lean`. The standard semantic gate preserves 7,619 old
theorem statements and 173 Spec definitions, `meaning_exact=true`. Text and
TCB gates, the linked-call check and all four integration suites pass.
Reproduction is in `tools/diag/c27-conflict-enum/README.md`.

## Measurements

These are native medians of three repeats on the same aws-dev host and
immutable production archive through main 804. The reference functions use
the already fast `Repo.files` shipped in 821. Thus the clean-case saving is
one current fast flatten, rather than the older 2,038+850 ms observation.
The driver extracts actual main log prefixes, including concurrent changes;
an individual change's dependency snapshot would miss the broken trees.

| Actual main prefix | File lists, old → new | Complete conflict paths, old → new |
| --- | ---: | ---: |
| 699, unflattenable, 30 tree conflicts | 5,613 → 1,433 ms | 6,499 → 2,248 ms |
| 705, unflattenable, one tree conflict | 12,665 → 2,525 ms | 15,034 → 5,391 ms |
| 704, unflattenable, 30 tree conflicts | 4,142 → 967 ms | 4,554 → 1,481 ms |
| 804, clean tree | 1,021 → 698 ms | 5,307 → 5,087 ms |

Exact native results match in every repeat: **mismatches 0**. Process peak
RSS is 4,741,340 KiB (4.52 GiB), including state loading. Loading is timed
separately. The clean case's complete report still spends about 5 s in
`treeConflicts`; its total changes little. The historical-name index removes
repeated whole-op scans, while that conflict detection calculation remains.

A separate serial HTTP comparison refreshes a full, unchanged 1,534-file
checkout based on 804. Both daemons use the same private prefix, hot paths,
one planner and no production directory. Old/new replies are byte-identical,
both exit 0, and neither objects nor log changes: **mismatches 0**.

| One cold HTTP request | Old | Candidate |
| --- | ---: | ---: |
| Initial flag-table load (`rows_ms`) | 136,419 ms | 133,269 ms |
| Child planning (`attempt plan_ms`) | 109,463 ms | 111,927 ms |
| Server request | 245,960 ms | 245,230 ms |
| Client wall | 247.909 s | 246.668 s |
| Sampled parent peak RSS | 9,729,056 KiB | 9,749,804 KiB |
| Sampled child peak RSS | 8,162,536 KiB | 8,184,632 KiB |
| Sampled child private peak | 2,656,296 KiB | 2,668,240 KiB |

This single cold pair demonstrates equal behavior, without a clear total
planning speedup. The directly measured clean file-list saving is 323 ms;
other refresh costs dominate. The old broader whole-refresh latency target
is not claimed by this patch. Parent and child maxima are separate samples,
not summed physical memory. The isolated binaries are based on source 823,
before 824's replay/shared-load work and 831's declaration-read import change.

## Integration

Refreshed from 823 onto actual head 839 with no open items or conflicts.
The per-item board migration 827, P3's 824 and P7's 831 are preserved. The two
owned existing modules still differ from their old versions only by the
proved additions. The isolated benchmark binary is retained separately;
the integrated binary passes fresh native/default, all 22 axiom reports,
`no_sorry_text 0`, TCB, linked calls, board check and all four integrations. The final
60-edit crash test acknowledges every landing exactly once.

Exact input hashes, raw repeats, binary hashes, HTTP timings and gate
results are recorded in `C27-R-refreshcost-evidence.json`.


The inherited `C27-R-refreshlane` item lacked an integer `ord` at 839.
Adding 2300 preserves its existing final position: the assembled board is
byte-identical before/after that metadata repair; all old fields are intact.

The exact lead-assigned enumeration work is recorded as completed on
`C27-R-refresh-conflictpaths`. `C27-R-refreshcost` stays active with its
broader latency criterion intact. This is the default board decision:
record the proved component fix without declaring the still-slow complete
refresh solved. No other algorithm owner is reassigned.

Integrated Linux binary: `.worker/c27-conflict-enum/mochid.head839`, SHA256
`091a79794c79ba08c26a10ab1d61334c6ad79411b9e29e8b5a71be6c6c25a151`.

Final landing checkout: **fresh head 843**, preserving the subsequent 840 show
error and 841 replan cache. Its native/default, 22 axiom reports, `no_sorry_text 0`, TCB,
linked calls, board and all four integration suites pass. The final crash
suite reports 60 edits, 62 attempts, 2 kills and 6 quiet-point checks, every
acknowledged landing present exactly once. The head 843 manifest checks all
1,812 original files: only the two owned Lean modules (insertions only) and
the two board records differ; every original Spec file is byte-identical.

Final integrated Linux binary: `.worker/c27-conflict-enum/mochid.head843`,
SHA256 `847a2fe0e445eb99f552f00f98618ed73a00f719fa7beb55a3c6d822a8275e33`.

Implementation receipt: **change 847 landed with clean flags**. The source
workspace was verified clean at 847. This documentation update records that
receipt and fixes the two SHA256 labels; it changes no runtime source.

The concurrent 848 board repair selected ord 2075 for refreshlane, while this
landing's mechanical missing-ord repair selected 2330. Both complete item
objects are identical apart from `ord`. The fresh-head 850 resolution keeps
848's deliberate placement 2075 and every non-ordering field unchanged.
