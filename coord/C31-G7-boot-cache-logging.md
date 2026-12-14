Current merge: see `C31-G7-boot-cache-merge.md` and its evidence JSON. It combines1054 logging with1055/P6 phase clocks, retaining both checkedMemo validations. Lead confirms production was loaded and bypassed these caches; the prior historical audit is closed on that basis. Earlier refusal/restoration notes below are chronological evidence, superseded by fresh-head1065 merge.

# Cache outcomes at boot (1039 audit)

Lead reports production boot 1039 at 55.7 s versus 38.6 s at 1021, while deployment statement checking and build-cache fill drove box load to about 20. These are supplied observations, not independently collected measurements.

**The production journal and cache timestamps remain unverified.** From this Framework, read-only SSH attempts to the configured box's root, syp and kirancodes accounts all returned `Permission denied (publickey,password)`. This is the existing C27-D-boxaccess limitation. No production process or file was changed. Default: finish the diagnostics change and provide the read-only audit command; do not invent a cache hit/miss or a numerical contention correction.

Code facts that constrain the interpretation:

* These caches are used by mapped/footprint boot. The checked-in service launches `serve --hot`; the selector requires `--footprint` or `MOCHID_FOOTPRINT=1`. The live unit/drop-ins have not been inspected. A loaded boot bypasses both caches.
* At 1039, even an accepted saved locator/index proposal is compared with the full original `locsIx` builder. The text cache is compared with the result of the original full streaming builder. Thus a proposal match still performs rebuild work. Hashes alone do not certify semantic canonicality; the earlier safety correction intentionally withdrew the unchecked warm-boot speedup.
* The old matched-proposal messages said `kept`/`extended` and `exact canonical validation passed`. That described the comparison, not work avoided. Absence of a `reused` message cannot establish whether a candidate was read or accepted.
* An unchanged, matched locator cache normally leaves its payload/stamp timestamps unchanged despite rebuilding the reference in memory. Text preparation rewrites its canonical file and stamp even on a match. Timestamps must be interpreted together with the journal's selected boot mode and outcome.
* The extra 17.1 s cannot be divided into cache cost and scheduling contention from two wall times and load average alone. No claim is made that load caused a specified part of it. P6 owns publication/listen; this change does not touch that window.

The change emits one cache outcome per ordinary preparation: `boot cache locator/index: rebuilt: <reason>` and `boot cache text index: rebuilt: <reason>`, with `wall_ms` and row counts. Reasons distinguish matched saved/extended proposals that required full canonical validation, malformed/missing cache files, invalid framing/encoding, prefix/hash/bounds failures, and a semantically noncanonical proposal. Text builder failures also report why the index is unavailable. A loaded boot explicitly logs `disabled (loaded mode)` for each cache. No branch is labelled `reused` because none bypasses canonical rebuilding. An exceptional writer-table validation retry can invoke locator preparation again; each preparation reports its own outcome.

On a box account with journal access, run the read-only collector under `fleet-run`:

```
fleet-run sh tools/diag/c31-boot-reuse/inspect-boot.sh '<1039 deploy window start>' '<window end>'
```

It reads the unit WorkingDirectory, journal and four cache timestamps; current load is labelled audit-time only. A later deployment may have overwritten the text cache timestamps, so those cannot recover a historical outcome by themselves.

Validation: native build (1,162 jobs), default build (602 jobs), all eight loaded/mapped remote/retry/crash/limits suites, and the expanded cache regression suite passed (`mismatches 0`). The statement gate preserves all 8,361 old statements and 173 Spec definitions with exact meanings. `no_sorry_text: 0 found`; TCB 80 entries/98 files. All four existing canonical-selection theorem statements and their standard-axiom sets are unchanged; no new pure function or axiom was introduced. A loaded empty-store boot reports both disabled messages exactly once.

The exact tested Framework binary is `/tmp/boot-cache-log-tested-bin/mochid`, SHA256 `42d331e853acf6a2c98a278778e3824702f44c5fd3f65f3c9a128335f686f07d`. This is NixOS-native; the lead's normal deployment must build on the box.

Copy validation: full Cove and the retained complete-frame production prefix32 with all original objects both reproduce the original canonical index/text bytes; all three complete production-prefix32 native replies also match the 1021 reference, `mismatches 0`. Store objects/log hashes are unchanged. Cove boot 109.9 s, process CPU 109.0 s, peak 806,836 KiB (826,200,064 bytes); production prefix32 64.9 s/63.9 CPU, peak 389,332 KiB. These are local copy measurements under variable shared load and are not measurements of production1039. The former full-prefix794 baseline readiness failure remains recorded in `C31-G7-boot-cache-checks.md`; no new claim of passing that publication case is made here.

The workspace was refreshed to1042; earlier stale-only acknowledgment landed1046 with new L1046 because diag1043 touched the daemon. A subsequent refresh was refused by the pre-existing main conflict F1572905 in `spec/Mochid.lean` (diag1043/older1001 branch). This patch edits only the two cache IO shells, adds the two loaded-mode diagnostics, tests and this evidence; it does not take over another worker's conflict or P6's publication code. The main conflict needs its owner's merged version to preserve these cache logs.

Machine-readable gate results, source/binary hashes and copy measurements: `coord/C31-G7-boot-cache-logging-evidence.json`. Historical production journal/timestamp verification remains pending box access (C27-D-boxaccess).

Recovery: 1054 accepted the patch with stale/conflicted daemon flags. Refresh eventually completed at1056, reverting the logging functions and removing the still-imported `Mochi.Foot.CompactOnce` module. Restored only the exact tested two IO functions/loaded diagnostics and the byte-identical tested CompactOnce module, preserving P6 publication code. A fresh native build passed; its executable is byte-for-byte identical to the fully tested frozen binary, so the runtime/copy gates above still cover this program. Left the foreign C31-G7-ready board conflict untouched. Resolving only own L1046/L1054.

Final server result: resolving own L1046/L1054 was refused because the base contains foreign F1614579 on P6's `coord/tasks/C31-G7-ready.json`; the server says a landing would implicitly keep one side and discard the others. Per the lead's ownership boundary, that conflict is not resolved here. The exact-tested restored code is currently **unlanded** in `ws/boot-checked-p5-close`; 1054's diagnostics were overwritten by main repair1056. No queued mutation remains. Historical production audit still needs journal/timestamp access.
