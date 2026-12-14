# Preserve both boot-cache validation/logging and P6 phase timing

Fresh head1065 workspace `boot-cache-merge-p5` resolves dropped-edits flag F1572905 between1054 (cache rebuild reasons) and1055 (P6 phase timing). The saved changes in `.worker/c27-gates/c1054.txt` and `c1055.txt` were compared explicitly. Every reported dropped line survives:40 from1054 and4 from1055.

The daemon retains both exact canonical comparisons: `checkedMemo (locsIx ob lb)` before returning/publishing the locator and index, and `checkedMemo canonical` after the original streaming text builder. The two cache IO function bodies exactly match the already tested1054 implementations. A cache hit does not bypass either builder. Cold, malformed, stale and semantically forged proposals report rebuild reasons; matching proposals explicitly report that full canonical validation was required. Loaded mode reports the caches disabled.

All three P6 changes are retained: phase lines contain the daemon's own monotonic `at_ms`; the forcing phase is named `reader indexes`; and the `CompactOnce` runtime import is removed. This fresh merge does not add the abandoned CompactOnce prototype. P6's board conflict F1614579 was left to P6 and is now closed. P6 was not listed on the local Cove board, so the merge plan/default was recorded on C31-G7 and proceeded without an interactive question.

No existing theorem statement or specification definition changed. Against the refreshed head1065 source, the gate reports8,441 old theorem statements/173 Spec definitions unchanged, no theorem additions, exact meanings. The cache proof modules are unchanged. `checkedMemo_eq` and `checkedMemo_hit` use no axioms; `checkedLocsIx_eq` and `checkedTextIndex_eq` use only `propext`, `Classical.choice`, `Quot.sound`. The selected canonical values need no healthy-cache, canonical-prefix or hash-injectivity premise; the original durable-store/IO and writer-table contracts remain as documented in TCB.md. No new function, axiom or external implementation was introduced.

Validation: native1,160/default602 builds; final native rebuild after preserving P6's exact comments; corruption/reseal/rollback/regrowth cache suite; all eight loaded/mapped remote, retry, crash and limits suites; no_sorry_text0; TCB80 entries/98 files; board check. All passed. The cache suite additionally checks the daemon-clock `reader indexes` phase. The rebuilt daemon is byte-for-byte identical to the frozen copy-tested executable:

`/tmp/boot-cache-merge-tested-bin/mochid`

SHA256 `7086a431854a6c264d5bea5cb32c1f42a62300c9759b9f17c5610d5b8a195896` (Framework/NixOS build; normal deployment builds on the box).

Copy validation: full Cove and the complete-frame production prefix32 with all original objects reproduce both canonical index files. All three complete native production-prefix32 replies also match the1021 reference. `mismatches0`; objects/log hashes unchanged. Both cache outcome lines are present exactly once, all phase timestamps are monotone, and `reader indexes` is retained.

| Copy | Ready | Process CPU | Peak RSS |
| --- | ---: | ---: | ---: |
| Production prefix32 |100.9s|96.6s|347,536KiB|
| Full Cove |140.6s|138.7s|782,080KiB (800,849,920 bytes)|

These are correctness/memory checks on copies under shared load, with no performance improvement claimed. The former full-prefix794 baseline readiness failure remains disclosed in `C31-G7-boot-cache-checks.md`; this merge makes no new success claim for it. Lead confirms production1039 ran loaded, so it bypassed these caches; the earlier live-boot cache question is closed on that basis.

Full gate outputs, source/binary hashes, dropped-line coverage and copy results: `coord/C31-G7-boot-cache-merge-evidence.json`. The resolution names F1572905 only; L1054/L1055 were already resolved by1061 and remained open solely through this shared dropped-edits flag. No foreign landing or board flag is resolved.
