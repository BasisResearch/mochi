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
