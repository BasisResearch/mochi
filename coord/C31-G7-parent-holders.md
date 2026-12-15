# Parent table holders: P5's stamp allocation step

P3 owns the complete Cove U parent phase profile and daemon integration
(`C27-S4-P0-parent-U`). P5 owns the flat-prefix, text-index and bounded-read
table modules. The split proposal landed cleanly in 1473.

`Shell.FlatBoot.publish` currently forces `S.bytes` solely to write the stamp.
`SnapF.bytes` forces the immutable objects thunk and concatenates its tail.
The thunk retains the resulting immutable prefix even after the stamp write.
The new `Shell.FlatPublishStamp` writer takes a two-scalar prefix summary and
folds only the appended tail. It produces the existing v2 stamp and payload.

`extend_eq` and `stamp_eq` identify its size and hash with those of the complete
concatenated bytes, without any health or collision-freedom premise.
`write_eq` and `publish_eq` prove equality to the original complete IO actions.
They use only `propext`, `Classical.choice` and `Quot.sound` (the first two
arithmetic/hash proofs do not use choice). No old function or statement changes.

The summary must be computed from the already checked boot object bytes.
P3's proposed integration stores it in `FootRuntime`, and passes `S.ot` to
both publication calls. `SnapF.extendBy` retains exactly the same `S.o`, so
this summary remains applicable after every append. The helper alone is not
wired into the daemon; integration lines remain reserved for P3 pending the
board agreement and parent phase attribution.

Isolated native stamp-only A/B/B/A, six Lean threads, both fleet measurement
locks, private auxiliary output directories, immutable input objects/log:

| Input | Old peak KiB | New peak KiB | Old write ms | New write ms |
| --- | ---: | ---: | ---: | ---: |
| Cove, 277 MiB objects | 606,192 | 321,524 | 692 | 26 |
| Production copy, 148 MiB objects | 339,964 | 188,428 | 348 | 24 |

The table conservatively reports the larger peak and write time in each arm.
The checked-boot summary pass is included in both arms. Every output payload
and framed stamp is byte-for-byte identical: eight runs, zero mismatches.
This microbenchmark uses the real immutable object/log bytes and saved rows
with a short synthetic byte tail; it does not load or validate a complete store.
Final reproducible results (including unchanged input hashes):
`coord/C31-G7-parent-holders-stamp.json`; native driver:
`tools/diag/c31-parent-holders/StampCheck.lean`.

This isolates an allocation in the table writer. It does not establish the
whole-U parent budget, nor attribute P3's pre-U checkout peak to this writer.
The old full1440 comparison predates flat-prefix publication persistence.

Gates: 9,996 old theorem statements and 173 spec definitions unchanged;
all four new equalities standard axioms; native/default builds, eleven runtime
suites, eight publication/damage cases, flat conflict regression, text gate 0,
TCB and board checks pass. Mandatory fuzz: seven pass, one documented expected
textgate failure, zero unexpected failures. The first runtime attempt hit a
helper port collision; the complete suite passed again using private ports
outside the kernel ephemeral range, with all assertions unchanged.
