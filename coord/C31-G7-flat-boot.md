# C31-G7: cheap historical flat-table boot

Latest integrated result at 1145: **26.851 s warm / 38.719 s cold**, versus
**36.604 s loaded** on the same 794-landing store. Both pass the 1.2x target.
The isolated implementation comparison is below; refreshed gates and copies
are recorded in the integration section.

codex-s4p5; source base 1124, coordination claim 1125. Tested native binary
`/tmp/boot-flat-shared-bin/mochid`, SHA256
`b501ec327ed8af50dd91969b88af12a524cb50be063e6d3412ed261d0e942f62`.

The 794-landing production prefix now boots mapped in a median 25.800 s,
against 32.502 s loaded on the same final binary (0.794x;
target <=1.2x). Cold boot with no auxiliary files takes 25.791 s
(0.794x loaded), also passing. The new code reuses the canonical compact change metadata for
historical flat-table construction and retains incremental advancement after
publication. It adds no persisted cache or cache-provenance assumption.

Three terms caused the delay. First, first publication had no flat table and
`buildFlatTab` decoded complete writer objects repeatedly for historical file
snapshots. `advanceFlatKeys` uses the existing `snapshotKeysReader`, sharing
compact key metadata and the prepared op reader. In isolated tests that cut
publication from 408.135 s to 4.744 s. Second, the metadata profiler found
151.961 s in `makePackedColumns`: `objOps` filtered every edit again per file.
`objOpsGrouped` uses the existing proved deduplication and grouping builders
once, preserving exact key order, operation IDs and positions. PackedColumns
imports its compiler equality before it is compiled. A third cold-boot term was found during verification: the 4096-bucket
writer-table builder reconstructed the entire bucket array inside each bucket
lookup. Native C confirms that repeated call. `writersTabsShared_eq` preserves
all four canonical tables while hoisting that array once. Set-based writer-key
deduplication (`writerStepGrouped_eq`) also preserves the old writer step,
including the tree key and original order, but did not resolve this third
term by itself. Initial cold samples of 84.356 and 124.990 s failed the target;
the final cold sample below includes the shared bucket array. The initial
warm combined sample had 9.241 s of reader preparation, 2.103 s of publication,
and 18.319 s native boot. Existing mathematical definitions and theorem statements are unchanged; only
the runtime call sites select the new proved functions.

`headIs` is not a missing disk index. It certifies a linear history. This seed
first loses it at landing 10: deps [7], previous head 9. `headIsOf_none` proves
it stays none after any further landing on a nonempty history. Production
retaining this prefix must therefore have none too, even after later merges.
The same branch is tested with all auxiliary tables absent, present and grown.
Reproduce the header trace with `python3 -B tools/diag/c31-boot-reuse/head-trace.py STORE`.
The trace is diagnostic; the daemon's existing canonical scan validates bytes.

## Proofs and assumptions

`advanceFlatKeys_eq` and `buildFlatTabKeys_eq` identify the new result with the
existing flat-table functions under successful load, `st.Inv`, `Rd.Agrees` and
`KeyCache.Valid`, the existing compact reader's premises. They add no new
runtime invariant or cache-health premise. `lineKeysGrouped_eq`,
`objOpsGrouped_eq` and `objOps_eq_grouped` hold for arbitrary compact objects,
including duplicate IDs and unsorted keys. `writerStepGrouped_eq` identifies the writer fold with `Disk.stepG`
on every input. The original definitions remain.
`writersTabsShared_eq` identifies all four output tables with `writersTabs`
unconditionally, for any map and bucket count. All eight proofs use only propext, Classical.choice and Quot.sound (the head
lemma needs only propext). Existing faithful mmap/filesystem, pinned reader,
and immutable prefix-cache obligations remain; no new FFI or trusted entry.

## Measurements

| Copy / mode | Boot s | CPU s | Peak KiB |
| --- | ---: | ---: | ---: |
| 1124 production 794, mapped | 597.376 | 595.66 | 3399736 |
| cold794 | 25.791 | 25.65 | 3421004 |
| loaded794-1 | 28.749 | 28.66 | 4707592 |
| mapped794-2 | 25.084 | 24.92 | 3420740 |
| mapped794-3 | 26.517 | 26.33 | 3419324 |
| loaded794-2 | 36.254 | 36.07 | 4660240 |
| cove-warm | 52.785 | 52.52 | 769200 |
| cove-cold | 69.658 | 69.32 | 777948 |
| cove-loaded | 101.682 | 101.29 | 4765076 |

Each sample starts from a private reflink of the same immutable seed. The
production prefix has 794 landings, 805 object frames and 126750457 object
bytes. Cove has 16894 landings. Warm samples copy canonical auxiliary tables;
cold samples start without them. After a cold production sample, the loaded/mapped production order is
L-M-M-L, using the same binary and options except explicit mode. All production
samples use `--hot --plan-pool 2 --plan-in-process --pulls`; Cove boot-only
samples use the normal child mode. The final binary includes the default
2000-landing loaded replay bound; it does not apply to mapped boot. All heavy
final samples and footcheck run serially under both shared memory-test locks.
The baseline source differs only by the measured implementation changes;
other-runtime-suite activity during its single sample is recorded in load/CPU
logs. Do not treat incidental single-sample wall differences as a new fix.

Initial pre-writer and pre-shared-bucket data, including both failing cold
samples, remains in the evidence JSON and `/tmp/boot-flat-final-perf-results.json`
and `/tmp/boot-flat-ship-perf-results.json`.

All three complete native reply bodies and headers match the 1124 reference
exactly in every production sample. Canonical index, locator, text-table and all four writer-table
bytes match, and objects/log hashes stay unchanged. Mismatches 0. Cove cold
and warm peaks are below the decimal 1 GB bar. The mixed-history production
copy still uses about 3.5 GB at peak; this fix establishes its time target,
not a general sub-1-GB memory bound.

## Gates and reproduction

Native/client/facts 1190 jobs, default 605 jobs, footcheck target 578
jobs: passed, build threads <=6. Statement gate: 8537 existing
theorem statements and 173 spec definitions unchanged,
exact meanings. Selected axioms standard only, no_sorry_text 0, TCB unchanged
83 entries/101 files. All eight loaded/mapped remote, retry, crash and limits
suites pass. Cache reuse/reseal/corruption/rollback/regrowth passes. The new
nonlinear fixture compares 13 cold/warm/delta historical checkouts with the
loaded local reference. `footcheck_p5` prints mismatches 0; whole oracle peak
4878048 KiB. This is the loaded-oracle test's peak, separate from
mapped-daemon peak in the table. Its executable SHA256 remains
`f122ea26367c92cf778b17ec09873e4f1cc04dca8ca17a37d4a0327fd7c25284`
across the writer-table change; the large oracle was not rerun unnecessarily.

Run `python3 -B tools/remote/flat_boot_test.py` after building mochi/mochid.
For the copy comparison use `tools/diag/c31-boot-reuse/run.py` with the binary,
seed, a fresh output directory, optional `--aux`, explicit `--loaded` for the
loaded arm, and `--ready-timeout 1800`. Full machine-readable phases, source
hashes, replies, proof/gate output and paths are in
`coord/C31-G7-flat-boot-evidence.json`. P3 was notified on
C31-G7-production-publish before the implementation. P6 metadata/listen source
and production processes were not changed.

## Integration at 1145

Landing 1143 was accepted with a stale read of `Mochid.lean` from concurrent
1139 (`itemsc`); no text conflicts. Refresh 1145 retains the loaded-boot
ancestor loader and checkpoint routes alongside this fix. The entire mapped
daemon suffix (from `footprintPhase` onward), both proof modules and the
PackedColumns import are byte-identical to the tested isolated patch. No
concurrent definition was replaced.

The refreshed native binary is `/tmp/boot-flat-integrated-bin/mochid`, SHA256 `ddf48ee8475f719501191d0c6b72017e4f6a8dd7b029c789503b139060c0a037`.
Native/client/facts 1202 jobs and default 612 jobs pass. The statement/spec
gate passes again against 1124: 8537 statements and 173 spec definitions
unchanged; the JSON includes three informational checkpoint fingerprints
from concurrent implementation refinements. All eight selected proofs remain
standard-axiom only, no_sorry_text 0, TCB 83 entries/101 files. All ten runtime
suites pass again. The large footcheck executable remains unchanged.

Fresh L-M-M-L medians on the same 794-landing production prefix are
26.851 s mapped versus 36.604 s loaded (0.734x).
Cold mapped boot is 38.719 s (1.058x loaded). Both pass <=1.2x
after incorporating the concurrent loaded-boot optimization. Complete native
replies and headers in all five production runs, canonical cache/writer-table
bytes and immutable source hashes all match. Mismatches 0. The extra refreshed Cove confirmation was cancelled before starting while queued behind the memory-test lock. The original paired Cove peaks above pass the bar; the mapped daemon suffix at 1145 is unchanged. All required production-prefix gates are complete. All samples
remain serialized under both memory-test locks. The machine-readable
integration evidence preserves every phase, load/CPU sample and source diff.

| Integrated copy / mode | Boot s | CPU s | Peak KiB |
| --- | ---: | ---: | ---: |
| loaded794-1 | 40.944 | 40.72 | 4687904 |
| mapped794-2 | 26.185 | 26.04 | 3341716 |
| mapped794-3 | 27.517 | 27.37 | 3342436 |
| loaded794-2 | 32.264 | 32.13 | 4688892 |
| cold794 | 38.719 | 37.11 | 3395020 |

## Final checkpoint-cache integration

1147 resolved 1143 but was itself marked stale by concurrent 1146. Refresh
1148 preserves that checkpoint-reply cache. The mapped suffix differs from
1145 solely by allocating an empty checkpoint reference and passing it to
the daemon constructor; the boot builders, validation, publication and own
proof modules are unchanged. The source comparison is in the evidence JSON.

The final native binary is `/tmp/boot-flat-final1148-bin/mochid`, SHA256
`471dfd4be23bb3ff8676555b6f77be022dd11759061e0832b7f5824c313ec69f`.
Native/client/facts 1202 jobs and default 612 jobs pass. The statement/spec
gate passes again (8537 statements/173 spec definitions unchanged; the same
three informational concurrent checkpoint fingerprints). All eight proofs
remain standard-axiom only, no_sorry_text 0, TCB unchanged. Focused integration
checks pass in both loaded and mapped modes, plus the 13 nonlinear checkouts.
The full ten-suite gate, five production-copy comparisons and paired timings
at 1145 remain the performance evidence for the unchanged boot algorithms.
The large footcheck binary is unchanged. No extra queued Cove process remains;
its redundant confirmation was cancelled before any directory or daemon was
started, and the original warm/cold Cove measurements remain recorded above.
