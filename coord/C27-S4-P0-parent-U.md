Mapped parent attribution at source1467 (diagnostic only).

Original full Cove1440 parent peak:2,018,876kB. Fresh-head1467 original42-request prefix:2,471,212kB;42/42expected replies and snapshotU preservation pass. Instrumentation and concurrent proof compilation exclude these timings from speed claims.

| Boundary | Parent RSS (kB) |
|---|---:|
| Boot: checked arrays | 700,548 |
| Boot: located frames 16894 | 374,468 |
| Boot: before scan | 374,468 |
| Boot: after scan | 734,468 |
| Boot: after index | 388,228 |
| Boot: after writer map | 392,324 |
| Boot: after writer cells | 709,808 |
| Boot: stamped tables | 674,864 |
| Boot: prepared tables | 675,244 |
| Boot: prepared text index | 728,048 |
| Boot: constructed reader | 962,480 |
| Boot: reader indexes | 972,848 |
| Boot: daemon record | 972,912 |
| Boot: runtime | 561,464 |
| Boot: machine | 561,464 |
| Boot: first publish | 564,924 |
| First tiny land: packet received/decoded (450bytes) |944,572|
| First tiny land: flat-prefix publication complete |1,409,096|
| Multihead checkout: packet received (31,420,842bytes) |1,186,340|
| Multihead checkout: Plan decoded |2,376,940|

The packet decode expands file contents into linked byte lists in the parent. Separately, flat-cache publication forces `S.bytes` to hash the full mapped objects prefix; kept boot validation extracts the same prefix beside already-built indexes. The replacement keeps reply payloads in arrays through a machine whose expanded transition equals `dNextF`, retains exact prefix size/hash for tail-only stamping, and validates/reads the boot cache before pure reader construction so the checked objects array can be released.

Detailed boot/request/subphase measurements: `coord/C27-S4-P0-parent-U-phases-1467.json`. Final quiet comparison and gates will be added before landing.

Staged memory cuts at fresh head1494 leave all855 existing `Mochi` source files byte-for-byte unchanged. Eight new modules give the packed Plan decoder/renderer and machine transition equality, exact prefix stamps/boot validation, the child cache producer round trip, unchanged metadata lookups, saved-row basis equality, and the finite appended reader equality. The native bootstrap uses a local IO reference to force the exact prefix hash before index construction; generated C confirms the array is released in that order. Canonical path/line rows are pinned atomically with their reader and flat table.

A controlled three-request checkpoint after the original first39 Cove requests (multihead checkout, disjoint snapshotU landing, next checkout) peaks at886,216kB against976,562kB. Its2,568 exact comparisons match, including every object/log/cache byte and workspace metadata after validating only the loopback endpoint. This isolates child publication and saved-path basis from the earlier packed candidate; it is not the full request or timing result. Full quiet comparison follows below when complete.

The large limits gate also exposed a repeated computation in the original generic appended reader: `wrt` deduplicated a6000-file change's write list again for every file. `AfterLookup.submitted_eq` hoists the identical list and finite op/write membership maps once, unconditionally. The isolated6340-file producer takes3.2s; the original mapped limits suite passes without changing caps. Diagnostic times are not used as Cove speed evidence.

Code step1501 landed with clean flags and an immediate clean workspace status. All head1498 gates, including exact statements/meanings and mandatory fuzz(7passed,1documentedexpected,0unexpected), pass. Loaded default unchanged. Full quiet51request Cove comparison uses this exact frozen candidate next.
