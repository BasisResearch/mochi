# Parent table holders: saved-row basis reader

The basis helper landed in1491; its stale flag closed in1497. Repeated
production-copy comparisons reduce the parent peak from2.72GiB to0.73GiB
with zero byte mismatches. The tested caller patch is ready for P3, who owns
its daemon integration and the full CoveU verdict.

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

## Saved-row basis reader

P3's attribution published in 1476 already owns the independent stamp update
and packed parent plan decoding. P5 therefore leaves those integration hunks
to P3 and takes the saved-row consumer in `statusBasisForFoot`.

A real checkout/landing on the 1,447-landing production copy localizes another
peak to the checkout's automatic compact-status basis request: parent
2,847,776 KiB (2.72 GiB), with the journal identifying `path=compact-status`.
The stamp-only private variant preserves every CLI/HTTP reply, objects/log and
table/stamp byte and lowers post-land RSS from 866,628 to 563,368 KiB, but
leaves this peak intact. This is distinct from P3's generic checkout packet
decode in the conflicted Cove U sequence.

`Foot.basisSaved` consumes the complete live paths and flattened line IDs
already retained in `f.saved`. `basisSaved_eq` identifies it with the existing
`basisTab`, under the original loaded-state invariant, reader/table agreement
and complete canonical-row contract maintained by `FlatBootReuse.advance_eq`.
The certificate is needed only for the requested base, so a later publication
at a different base falls back. It uses no `headIs` shortcut.

`readLinesA_fileLinesARd`, `readFilesRows_basis` and `canonical_basis` establish
the read equivalences used by that selector. All four proofs use only the
standard axioms. No old theorem statement or spec definition changes.

Empty saved rows fall back: this schema represents both an empty tree and an
unflattenable tree by no rows, while the old basis distinguishes `some []`
and `none`. Missing caches and other bases also fall back. Negative per-file
rows retain `none` rather than claiming an empty file.

Native comparison: 129 cases, zero mismatches, with non-vacuous negative file,
empty tree, conflicted merged tree, missing-cache and stale-base cases.
Integration is one call in `statusBasisForFoot`:

```lean
let some fs := Mochi.Foot.basisSaved (← f.saved.get) f.flat D.reads n | return none
```

P3 owns surrounding instrumentation and transport; P5 has left the actual
`Mochid.lean` file untouched while testing the call in a private native variant.
Fresh-head1481 gates pass: 10,014 old theorem statements and 173 spec
definitions unchanged, all eight new equalities on standard axioms, native/default
builds, eleven runtime suites, publication and negative regressions, text gate0,
TCB and mandatory fuzz (7pass/1documented expected/0unexpected). Both private
integrated variants pass all eight unchanged publication/restart/damage cases.
The isolated same-base1481 production-copy comparison now passes, with the
stamp optimization held constant (1,447 landings, original caps, pool1, six
threads, both fleet locks, no own concurrent builds/tests/production requests):

| Measurement | Old basis | Saved-row basis |
| --- | ---: | ---: |
| Parent VmHWM KiB | 2,851,496 | 764,420 |
| Checkout seconds | 10.194 | 6.647 |
| Landing seconds | 33.883 | 33.562 |

764,420 KiB is 782,766,080 bytes (0.73 GiB), below the decimal1GB budget.
All CLI/HTTP replies, objects/log and flat payload/stamp match literally.
The source copy is unchanged. Binary hashes, complete results and compared
files: `coord/C31-G7-parent-holders-basis.json`.

This shortcut covers the current nonempty saved base. Historical misses and
the diff-basis route retain their existing readers. P3's full Cove U/parent
verdict and its daemon integration remain outstanding; this component test
is not a claim that the complete U matrix has passed.

Reverse-order confirmation also passes: candidate758,984 versus control2,853,184
KiB; checkout6.686/10.853s and land33.631/32.827s. Across all four runs the
candidate maximum remains764,420KiB. All replies/store/tables match again.
The measured client is frozen at the evidence JSON path, verified against
the full pre-refresh backup by SHA256. New1494 validation recompiles the same
owned helper bytes after the concurrent ReplyEffect changes; it does not
relabel the measured prototypes as head1494 binaries.

## Final handoff and fresh-head gates

P5's helper and table-consumer handoff are complete. P3 should apply
`tools/diag/c31-parent-holders/basis-integration.patch` alongside its packed
transport and independent `FlatBootStamp`; actual `Mochid.lean` was not edited
by P5. Source1491 is landed and L1491 closed by1497. Earlier L1480 closed by1486.

Fresh1494 verification passes: native/default builds;10,023 protected theorem
statements and173Spec definitions unchanged with exact meanings; all eight
new equalities use standard axioms;129basis and54flat native cases have zero
mismatches; eleven runtime suites, eight publication/damage cases and the
negative-flat regression pass. `no_sorry_text` reports0; TCB94entries/118files
and the board check pass. Mandatory fuzz has7passes,1documented expected
C27-R-textgate-scope failure and0unexpected failures. Detailed local gate
records are in `.worker/parent-holders-p5/head1494-gates.json`.

The original state/reader/table agreements and complete canonical saved rows
remain explicit proof premises. Existing `FlatBootReuse.advance_eq` and
`canonical_extend` maintain that certificate. No new assumption, cache-health
trust or checksum-collision premise was introduced.
