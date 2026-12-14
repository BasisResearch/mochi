# Historical flattening: first gated step

The flags replay now carries each file's serial line-order fold between heads.
An appended suffix extends the saved fold; an exact prefix check, missing lookup,
or overwritten operation takes the conservative rebuild/invalidation path.
Persistent tree maps support shared order updates. This removes repeated serial
history folds on cache hits. Zombie, live, ranking and chain checks remain batch
work; the overall incremental-flattenability task stays active.

Two additional equalities remove replay copying: memo invalidation and old-log
projection finish before consuming the old state, and the replay accumulates
records backwards and installs the chronological log once. The earlier cached
prototype retained the old state across submit and was discarded after a slow
copy run; its time is not a successful benchmark.

## Proofs and assumptions

`pOrdStep_sim`, `pOrdFold_sim` and `pOrder_eq` relate the persistent serial state
to the old hash-based batch order. `ordCached_eq`, `ordCached_ok`,
`OrdMemo.OK.extend`, `orderFromState_eq`, `flattenCached_eq` and `cleanCached_eq`
establish the cached results and their invariant. Old operation lookups are
preserved across fresh registrations; repeated registered edit IDs clear the
order cache. Prefix comparison is exact, with the existing Lean pointer shortcut
and a constant-time head guard before the equality fallback.

`bootOrdersFold_shared_eq`, `bootOrdersFold_anc_eq`,
`loadRowsOrdersB_shared_eq` and `loadRowsOrdersB_anc_eq` preserve complete loader
results, including errors, for **all input bytes**. The cache invariant is
constructed and carried through the fold; no new healthy-store, invariant,
canonical-prefix or cache-trust premise is added. The existing first-use ancestor
loader still has its original reference-agreement boundary (`AncOrd`); the new
loader is unconditionally equal to that existing loader. The loaded boot seed
keeps its existing self-contained correctness proof.

`bootOrderState_eq_own`, `bootOrdersLinearGo_eq` and
`bootOrdersFold_eq_linear` justify ownership and log accumulation changes.
Compiler substitutions are imported before the original boot-seed and daemon
callers compile. No existing theorem statement or spec definition changes; no
new trusted entry, axiom, unsafe implementation or external primitive is added.
Printed capstones use at most `propext`, `Classical.choice` and `Quot.sound`.

## Paired copy measurements

Both arms use source base 1171, six Lean threads, pool one, immutable raw store
reflinks, and the same requests. Native old SHA begins `d26f42b0`; new SHA is
`67a64b73927df834d4b084a5cff539dd0533167efbdb80ee41e7d766345df737`.

| Copy and measured operation | Old | New |
| --- | ---: | ---: |
| Cove, 16,894 landings: first flags-table construction | 780.350 s | 167.445 s |
| Cove: complete conflicts request | 792.140 s | 178.662 s |
| Production copy, 1,151 landings: loaded certifying boot | 45.737 s | 41.367 s |
| Production copy: conflicts after certified boot | 8.078 s | 8.196 s |

Cove uses loaded mode with `--boot-rows-max 0` to exercise the first-use path.
The production copy uses loaded mode with `--boot-rows-max 1000000` to exercise
the certifying boot path. It is the full native production pull ending at 1151,
including landing 10 with `headIs=none`, rather than the old 794-landing prefix.
This change does not alter the default boot bound.

Both complete wire replies, their headers and both saved flags files match
byte for byte; raw object/log hashes remain unchanged. The production reply is
55,786 bytes and includes nonempty historical flags; Cove's is 49 bytes.
New parent peaks are 9,527,084 KiB on Cove and 5,704,480 KiB on the production
copy. These loaded differential runs do not establish a one-GB daemon bound.
The journal attributes the Cove improvement to flags construction; subsequent
planning is approximately 11 seconds in both arms.

Gates's original 392-second diagnostic repeated reads at the final head. A
separate actual intermediate-head profile measured 42 seconds serial folding,
49 zombie scanning and 44 live scanning, plus other graph and replay work.
Consequently this improvement is not attributed entirely to the serial cache:
the proved ownership and log changes are included in the measured binary.

## Gates and follow-up

Native/client/facts build (1216 jobs), default build (614 jobs), and elaborated
comparison of 8,634 existing theorem statements and 173 spec definitions pass,
including unchanged meanings. `no_sorry_text` reports zero; TCB file coverage is
86 entries / 104 files. Loaded/mapped workflow and retry tests, limits, both
crash modes, nonlinear boot and boot-mode selection pass. Additional refresh
tests pass 36 comparisons and publication tests pass 18. The native cache
differential driver passes 78,776 comparisons over 19,694 valid/malformed cases.

Reproduce the small native differential after building the daemon with
`python3 tools/diag/c31-incremental-flat/check-native.py`. The copy runner is
`tools/diag/c31-incremental-flat/measure.py`; serialize large runs under both
`/tmp/c27s4-footcheck.lock` and `/tmp/mochi-footcheck.lock`.

Structured results, hashes, resource readings and statement results are in
`coord/C31-G7-incremental-flat-step1-evidence.json`. Failed harness invocations
and the rejected prototype are recorded separately and excluded from gate
successes. The next implementation maintains per-vertex zombie/live metadata
over appended operations, with an exact graph-field check and batch fallback;
ranking and chain maintenance follow. Gates/P7 are tagged on the task item.
