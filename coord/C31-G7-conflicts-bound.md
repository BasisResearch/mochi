# C31-G7: local mapped conflicts without a whole-store scan

Prepared in `ws/conflicts-bound-p5` at base 1400. The freeze is lifted.
A fresh full backup preceded the refresh attempt against production 1432.
Refresh was refused because main has unrelated open conflict F1355546 on
`spec/Mochi/Impl/Agent/Cli.lean`. The full `diff -r` afterward was empty:
no files or staged edits changed. The default recorded on the board is to land
the tested edits from this base, as the refusal permits, then refresh and clear
this landing's flags when main permits it. Fresh gates are rerun before landing.

The local conflicts arm now uses the mapped next-inode counter rather than
materializing `ReplyRd.store` and folding every edit. Compact key metadata
answers the labels, dependencies and write sets. A flagged landing is fetched
directly by its change ID. Deleted-file targets share one tree grouping.
Absent or malformed saved flags use the existing cold checker with serial
line order and certified tree placements retained across prefix checks.

## Copy measurement

Actual CLI, 1,175-landing production clone, 2,423 files, 195 flag rows,
next inode 1,680,181. Fresh reflink copy per case; 4 GiB cgroup, swap disabled,
nice 10, six Lean threads. Cold means no saved flags, rather than flushed OS
page cache. Peak is GNU time RSS in GiB. Exit 4 is the expected open-items
result. Objects and log hashes remain unchanged in every run.

| Input and renderer | Wall seconds | Peak RSS GiB | Reply mismatches |
|---|---:|---:|---:|
| No saved flags; footprint tables present (JSON) | 30.90 | 2.223 | 0 |
| Saved flags (JSON) | 21.37 | 2.222 | 0 |
| No saved flags or footprint tables (JSON) | 33.29 | 2.224 | 0 |
| Malformed flags; cold fallback (JSON) | 31.76 | 2.223 | 0 |
| Saved flags (text) | 28.90 | 2.220 | 0 |

The worker's pristine **base-1400** control with saved flags takes 21.76 s /
2.532 GiB and returns the same JSON. Without saved flags it is killed at the
4 GiB cgroup cap after 31.32 s; the unit journal explicitly records
`oom-kill`. Separately, gates measured the later mapped-default/clientPlanTab
control at **over 1,500 s** without flags (board
`C31-G7-local-mapped-default`). That is a separately sourced baseline, not a
precise speedup ratio against this worker's base-1400 control.

The independent reference uses the unchanged loaded rows loader,
`Rd.ofState` and old `ConflictsRd.plan`. JSON is 56,213 bytes; complete text is
383,986 bytes. Both match byte for byte. The JSON reference takes 52.17 s /
5.455 GiB. The CLI table does not claim a local peak below 2 GiB.

The first text-reference drivers returned at an exit marker and omitted the
existing 229-byte refresh hint after it. The corrected diagnostic processes
every local action, as the CLI does. The original failed comparisons remain
in the raw artifacts; a final CLI text run passes byte-for-byte comparison
against the complete corrected reference. No implementation changed for that
driver correction.

## Proofs and assumptions

[ConflictsBound.lean](../spec/Mochi/Foot/ConflictsBound.lean) supplies
`nextId_eq` (mapped counter = old inode bound), `conflicts_eq`,
`conflictFiles_eq`, `items_eq` and `plan_eq`. The cached projections have
`planKeys_eq`; `preparedPlan_eq` closes key-cache validity with
`prepared_keys` and identifies the result with the old complete plan.

These use exactly the old reader agreement `Rd.Agrees` and loaded-state
`FState.Inv`. Equality to loaded flag semantics also uses the existing
`FState.loadB` relation and `Agent.TabOK`. Saved flag rows retain
`rowsForMain`'s existing prefix/hash/count/nodup validation and provenance
boundary. The cold route derives its rows using the existing certified
checker; it does not invent an empty table on failure.

[ConflictsMeta.lean](../spec/Mochi/Foot/ConflictsMeta.lean) proves direct
object lookup and compact metadata projections equal to the old scans.
[ConflictsCold.lean](../spec/Mochi/Foot/ConflictsCold.lean)'s `cold_eq` is
unconditional for arbitrary readers and key caches. Line-prefix reuse is
proved against the exact batch fold with a fixed op callback; tree reuse uses
the existing certified placement cache. All old failure and fallback results
remain. No saved-file assumption, disk format, axiom or trusted entry is added.

## Gates and artifacts

All 38 new proofs use only `propext`, `Classical.choice` and `Quot.sound`.
Build passes. The statement gate checks 9,808 existing theorem statements and
173 spec definitions: all four change lists are empty, `ok:true` and
`meaning_exact:true`. `no_sorry_text` is 0. TCB remains 94 entries / 114 files.

The generated-history differential passes 1,738 cases: 522 admitted, 1,216
correctly refused, zero mismatches. Eleven runtime suites pass (remote and
retry in both modes, limits, crash in both modes, flat boot, mapped selection,
refresh rows and read-after-land), as does CLI mode selection. The mandatory
fuzzer runner exits 0: **4 passed, 3 still failing as expected, 0 failed**.
Board check passes for 341 items.

Frozen binary: `/tmp/conflicts-bound-p5-release2-bin/mochi`,
SHA-256 `2cdd66c3cde7e7294a6fd45a9273ce6420cc1815937a93322e70cfa9dd2f9d8d`. It matches the workspace build.

[Machine-readable evidence](C31-G7-conflicts-bound-evidence.json) includes
the source/binary/store hashes, exact commands, individual timing/RSS rows,
all proof dependency audits, statement results and gate logs. Diagnostic
sources and reproduction instructions are in
[tools/diag/c31-conflicts-bound](../tools/diag/c31-conflicts-bound/README.md).
Private raw artifacts are `/tmp/conflicts-bound-p5-cli-release2`,
`/tmp/conflicts-bound-p5-cli-release2-text-final` and
`/tmp/conflicts-bound-p5-loaded-all-actions-text-reference.*`.
