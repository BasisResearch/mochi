# Current production history and loaded flags handoff

The fresh production snapshot boots on disk in **31.6 s cold / 29.7 s warm**,
against **55.3 s loaded**, using the same executable. Both on-disk boots finish
under 40 s. This is the actual production history pulled on 2026-12-14, not
the earlier 794-landing prefix or the Cove fixture.

## Snapshot and measurement

A full native `mochi clone https://mochi.kirancodes.me /tmp/boot-prod-p5-seed`
returned 2,302 records: **1,151 landings and 1,151 object frames**, ending at 1151.
Objects are 138,624,760 bytes and log 63,178 bytes. The trace in the evidence
records both SHA-256 digests and confirms the original nonlinear branch:
landing 10 depends on 7 after head 9. `headIs=none` throughout the retained tail.

Fresh reflinks run locally on Vibux, serially under both fleet memory locks;
no daemon opens the live production store. Cold means no auxiliary files,
not a flushed OS page cache. Warm uses only the cold run's generated caches.
Commands use `serve --hot --plan-pool 2 --plan-in-process`, plus `--footprint`
or `--no-mapped`. Limits retain the 2,000-landing loaded boot-row bound.
The frozen binary is `/tmp/boot-flat-final1148-bin/mochid`, SHA
`471dfd4be23bb3ff8676555b6f77be022dd11759061e0832b7f5824c313ec69f`.
A fresh native build of workspace 1152 produces exactly the same bytes; the
new proof-only handoff below leaves that executable unchanged.

| Mode | Ready s | Boot CPU s | Peak KiB | Ready RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| cold | 31.649 | 31.41 | 4,020,392 | 2,135,968 |
| warm | 29.740 | 29.56 | 3,938,844 | 2,044,364 |
| loaded | 55.267 | 55.04 | 5,553,628 | 5,266,828 |

These peaks are for Mochi's mixed production history, not a general sub-1GB
claim. The existing Cove memory gate is recorded separately. Each native
response (full clone, current-prefix pull, divergent-prefix error), including
all headers and bytes, is identical between all three modes: **mismatches 0**.
All ten auxiliary files (seven payloads and three stamps) match cold versus
warm. The source store's object/log hashes remain unchanged. The evidence retains native
phase clocks, rebuild/reuse reasons, CPU, load and memory for each run.

## Handoff to Gates: C27-R-loadedboot-998

`spec/Mochi/Hot/FlatCleanTab.lean` exports `headFileCleanTab st tab f`.
Call it for canonical file key `fileKey f` once a flat table for the same
loaded head is already available. A present entry with
`st.headIs = some table.c` answers `true` with a hash lookup.
`headFileCleanTab_eq` proves exact equality to `headClean st (fileKey f)`
under the usual `st.Inv` and `TabIFor st tab`; `headFileCleanTab_hit` exposes
the fast branch. Both use only the standard three axioms. Normal library
build imports the module; the daemon does not yet call this adapter.

The proof chain is `TabI.OK` for the entry, then `Inv.headIs` to identify the
historical view with the merged head. A missing entry **must fall back**:
`TabI.OK` certifies presence only and `TabI.step` visits only previous entries,
so absence can also mean a new or uncached file. Tree key `[]` stays on the
existing tree cache. With `headIs=none`, a last-landing table is not a
certificate for the merged head; the adapter keeps the old reader.
The table for the final state cannot certify earlier replay states.

The table does NOT make computing a newly written graph's flattening free.
`buildFlatTab` and `TabI.step` still invoke `FL.flatten` for those graphs.
My 1150 change cut historical snapshot decoding and writer bucketing; it did
not implement incremental line flattening. Gates's 392.074 s over 41,828
just-written keys is paid once per changed graph. Carrying this table just
for flags would move that work into its construction. Reuse helps only if
that exact intermediate graph was already flattened for another consumer.
Gates should retain ownership of replay integration, with the default:
reuse certified hits and profile the remaining flattening; removing the
392 s itself needs an incremental flattenability result over changed graphs
(or a cheaper equivalent flatten test), not a final-state table lookup.
This limitation and the concrete adapter are also on the board.

## Gates

The native/client/facts and normal library builds pass with at most six
threads. New adapter build prints only `propext`, `Classical.choice` and
`Quot.sound`. `tools/no_sorry_text.py spec`: 0; TCB check: 83 entries/101 files.
The statement gate compares 8,634 existing theorem statements and 173 spec
definitions against the prior clean 1150 workspace: unchanged, with exact
meanings and no changed fingerprints or approvals. The result is retained
in the evidence. No existing definition or statement is edited; the only
source changes are the new adapter and its normal-library import. No new
trusted code or cache contract is introduced. The prior complete runtime
suites and large footcheck_p5 mismatches 0 are historical gates of the exact
same executable, not new measurements on this snapshot.
