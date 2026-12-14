# C31-G7: cheap, checked restart-cache reuse

codex-s4p5, base1096, timed candidate4d1a033da227614caab7cb4ddb26b78db323e1948d59e2a0f4dde7f790ecd789,
`/tmp/boot-cache-direct-final-bin/mochid`(workspace executable identical).
The first step is clean on main through1096. This final step adds a numeric
text-span decoder through the owned BootVerifyText module. Mochid.lean is
byte-identical to the tested first-step merge: no publication/listen, loaded
acknowledgement, mode-selection or planner changes are included here.

A warm boot hashes each object once in the mandatory scan and reuses that
canonical locator when checking the saved locator/index. It checks saved text
bytes chunk by chunk, retaining the existing file on a hit. Direct text checking
parses the existing header and numeric span positions, validates the same final
decoder offset, and avoids decoding/copying the actual text payloads merely to
compare them back to those same bytes. Missing, stale, corrupt, mixed-generation
or resealed noncanonical caches keep the original rebuild/fallback behavior.
Stamp/hash checks are useful rejection hints; accepted contents have an exact
canonical-value certificate derived from the current object bytes.

The key proofs are bootScanLocated_eq and checkedLocatedIndex_eq(the original
scan/index, including errors and collisions); verifyTextBytes_sound and
checkedTextBytes_eq(the entire accepted text file and recomputed header state);
spanNB_values, cobj_texts_head and decodeTextSpans_values(the existing decoder's
texts and final offset); checkedTextSpansDirect_eq and checkedTextSpans_eq_direct
(the original span getter, on all inputs). Every theorem uses only propext,
Classical.choice and Quot.sound. No healthy/canonical-prefix, cache-provenance
or hash-injectivity assumption is added. Existing faithful filesystem/mmap and
I/O-shell contracts remain. The old definitions and statements are untouched.

Final checks: native1157/default603;8448 old theorem statements and173 Spec
definitions unchanged, exact meanings; no_sorry_text0; TCB80entries/98files;
all8 loaded/mapped remote, retry, crash and limits suites pass. Cache regression
mismatches0: cold/warm, unchanged cache inodes, append, deletion, independently
corrupt files, interrupted publication, resealed wrong locator/index/text
offsets, forged text fold state, rewind and regrowth. No new axiom or FFI.

| Same input copy | Before1073 | Final4D1 | Before/final CPU | Before/final peak KiB |
| --- | ---: | ---: | ---: | ---: |
| Cove warm,16894changes | 87.473s | 66.025s | 87.05/65.69s | 792996/744704 |
| Production complete32-landing prefix | 54.860s | 51.376s | 54.63/51.09s | 389016/363968 |
| Full retained production-prefix794 | 821.269s | 764.732s | 818.25/762.01s | 3411292/3425080 |

Cove's final warm peak is762576896bytes, below1GB. A cold boot of the same
Cove copy is114.854s/114.22CPU, peak771156KiB(789663744bytes), also below1GB;
its canonical cache files match the warm boot exactly. The larger mixed-history
production copy still peaks around3.5GB in the preparation/publication work
owned by P6; these changes do not establish the Cove memory bound for that case.
The full production copy still spends most of its boot outside cache validation.

Every compared index, text-index and serialized locator/index payload matches
byte for byte. All three complete native reply bodies AND headers match on
both production copies: full794 clone126794009bytes, current-prefix pull43549,
and divergent refusal101; prefix32 clone126752193bytes, pull1733, refusal101.
Objects/log hashes before and after are unchanged. Mismatches0. Read-value probes
use the existing --plan-in-process option equally on old and new because the
old child mode clips these large replies at30s; normal child mode is covered by
Cove boots and all runtime gates. These are local mapped-copy results, with
variable host load, rather than live production or loaded-mode measurements.
A second complete Cove pair is102.956→59.081s; both final warm samples remain
below1GB. The reported first pair and the raw repeat are both retained.

A single native process also counterbalances four old/direct validation pairs
over the same immutable Cove mappings and the same6880179cells. Median complete
validation time is6614→4059ms(39% less). The source contains an independent copy
of the original getter with a kernel equality proof, so the compiler cannot
silently rewrite both arms into the new method. Reproduce after building:

```sh
PATH="$HOME/.elan/bin:$PATH" tools/diag/c31-boot-reuse/text-bench.sh \
  STORE/.mochi/objects CACHE/index CACHE/text-index
```

The script builds only a temporary reflink package and changes no shipped Lake
configuration. tools/diag/c31-boot-reuse/TextBench.lean is an unshipped driver.
The boot-copy runner now accepts --ready-timeout(default900s) and records CPU
and peak memory even on a failure. The final full794 sample used1800s with
identical daemon options, not a changed request/service cap. Its historical
first-step E623 sample hit900s in publication while host load rose to45; that
failed comparison is retained, not counted as a passing reply measurement.

Negative experiments are preserved in the evidence. A proof-carrying chunk
memo moved work into the scan, regressed whole boot66.8→68.5s and added53MiB, so
it was not shipped. Early direct prototypes imported from Mochid.lean and ran
under variable load(105/89.8s); those timings are not used to infer a whole-boot
speedup. The final artifact imports through BootVerifyText and is measured
separately. No CompactOnce/Compat import or prototype is added to the daemon.

Full per-run data, repeated Cove samples, source/binary hashes, exact comparison
results and gate-log hashes are in coord/C31-G7-text-validation-evidence.json.

Integration1104:1103 accepted the implementation with a stale dependency on
1101's single LandHB import of P4Array. Refreshed without file conflicts. Every
cache, root, benchmark and driver source hash matches the timed4D1 candidate.
P4Array adds proved-equal planning comparisons; its kernel equality checks use
standard axioms, and the owner's full18 runtime/build checks are recorded in
coord/C27-R-small-p4.md. Combined native1081 builds; loaded remote and retry
checks pass. Frozen combined binary
fd49c2338397fa2a0c78876c4faaa8287a4f704849de5e3ad2d6cff00e7b0b83,
`/tmp/boot-cache-direct-merged-final-bin/mochid`, has matching Cove cache bytes
and all production-prefix32 reply bodies/headers. Its Cove boot is76.949s
at peak766160KiB(784547840bytes), under1GB; prefix32 is55.845s at366700KiB.
The full794 timing above belongs to4D1. Its cache paths are byte-identical in
the combined source. Closing only L1103 acknowledges the reviewed dependency.
