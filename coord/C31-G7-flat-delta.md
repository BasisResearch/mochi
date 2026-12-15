# Incremental historical flat tables, including written files

P5 owns the pure advance. Gates owns `FlatStore`, the sibling stamp, the persisted
`FlatSaved {c, files, m}` layout and daemon/client publication. This change adds
no persistence interface, shell action, trusted primitive, or old spec change.

`entryDeltaRd_eq` and `buildFlatDeltaFiles_eq` establish exact equality
to `flatFileRd` and the **complete** old `buildFlatTab`, including hash-map insertion
order. The caller has precisely the previous `FlatIncremental` contract:
`FState.loadB ob lb = .ok st`, `st.Inv`, `Rd.Agrees st`, `KeyCache.Valid R`, and
`TabIFor st old`. The optional file-order input equals `flatFilesRd R n`.
`buildFlatDeltaKeys_eq` and `advanceFlatDelta_eq` retain the same key-reader
substitution and complete-table advance contract. `advanceFlatDelta_ok` gives
the existing consumer invariant. There is no new causal, canonical-prefix, hash
injectivity, or ID-uniqueness assumption on callers.

On a checked last-parent/child pair, an unwritten file retains its saved IDs
immediately. A written file builds persistent live links from the saved positive
IDs, reads only that child's IDs and `R.op` metadata, then applies checked
inserts/deletes. An insert requires adjacent current live contexts and an absent
new key; a delete requires consistent predecessor/successor links. A miss,
missing old positive entry, non-parent view, or refused edit uses the previous
reader. The historical view does not depend on `headIs`, and is never substituted
for a concurrent merged head.

The proof uses the old graph and candidate order only in erased propositions.
`FlatView.of_flatten` extracts their certificate from an old positive batch
flatten. `FlatView.insert_checked` and `erase_checked` preserve the certificate;
`docDelta_sound` proves a successful checked trace is the new batch flatten.
`FState.BeforeAt` and `Inv.child_trace` derive fresh IDs, causal deletion and
absence of reverse happens-before from the existing `Inv`, operation positions
and one-parent relation. `snapshot_parent_apply_own` connects that trace to the
actual child snapshot, including written keys. The saved table needs only
pointwise `TabI.OK`; its reconstructed hash-map layout need not equal the old map.

The hit constructs links in O(live IDs log live IDs), edits them in
O(new operations log live IDs), then emits O(new live IDs). It does not read,
fold, rank or search the historical line graph on a hit. The table builder still
reads the current historical tree unless supplied its certified file order.
Merges and out-of-contract contexts retain the full fallback.

`buildFlatSavedDelta_eq` additionally proves equality of the **entire existing**
`FlatSaved`: base, complete ordered inode/path rows, and complete positive line
map. Its extra cache premise says the old path rows are canonical, as required
by the earlier optional file-order shortcut. `flatPathsIncremental_eq` reuses
them when the last-parent child does not write the root. A root write rebuilds
the old historical tree. `buildFlatSavedDeltaKeys_eq` and
`advanceFlatSavedDelta_eq` expose this to Gates without a new disk record.

On a scratch copy of the production 1,175-landing store, one genuine causal
landing appended one line to `docs/TCB.md` (52 writers, 2,773 old live lines).
The resulting store has 1,176 landings, 2,423 files, 492,997 live line IDs and
`headIs=none`. Fresh processes ran batch/delta/delta/batch with a separately
serialized canonical parent map and complete paths. Results:

| Full saved-table builder | Algorithm milliseconds | Whole process seconds | Peak KiB |
| --- | --- | --- | --- |
| Batch A | 8,029 | 20.753 | 2,239,476 |
| Delta A | 79 | 9.532 | 504,148 |
| Delta B | 77 | 10.736 | 555,372 |
| Batch B | 8,658 | 18.650 | 2,240,468 |

Median builder time is 8.344 s versus 0.078 s. Whole-process numbers also include
cold mapped metadata/index preparation; this is not a daemon boot measurement.
Old-parent preparation was separate (21.105 s, peak 2,155,028 KiB). Every arm
produced identical complete map bytes (1,489,722 bytes, SHA256
`1892c8857632e248293d77fcf0225e9f39a3722766150dd022a1c6035ce60e9d`)
and complete path bytes (94,471 bytes, SHA256
`333af58d18964da5b00e51f2587a41be1da59737d2829c59c4d8d5fc07b440fc`).
An independent loaded `FState.loadB`/`TabI.build` oracle produced the same map
(53.117 s, peak 5,395,328 KiB). Input source and scratch-store raw hashes stayed
unchanged throughout. The written-file trace admitted exactly one edit, refused
none, and read one new operation. All comparisons report **mismatches 0**.

The combined improvement includes the earlier unwritten-file reuse and cached
tree paths; it does not isolate the new line editor's share. Fifteen additional
isolated complete-table comparisons on unmodified production 1,175, its genuine
1,172 log prefix, and Cove 16,894 also match. Without cached paths their median
batch/delta times were 8.556/8.112 s, 9.176/4.056 s and 14.039/1.208 s. The
production merge safely falls back. Their whole-process peaks were about
2.2 GiB, 2.2 GiB and 0.94 GiB: the historical tree remains a material cost there.
Six further batch/thin/delta comparisons on the scratch-edited store match.

Final gates on source base 1281: all 9,217 old theorem statements and 173 spec
definitions retain exact meanings; all old Lean source files are byte unchanged.
New module build 458 jobs, native shipping build 1,344 jobs, default 621 jobs and
eleven loaded/mapped runtime suites pass. `no_sorry_text` is 0; TCB stays at
93 entries / 112 files. All primary proofs print only `propext`,
`Classical.choice`, `Quot.sound`. Native comparisons pass 36 mixed full-table/
full-saved cases and 1,885 causal traces (5,760 checks; 105 admitted and 1,780
refused), all with zero mismatches. Full run data and source hashes are in
`coord/C31-G7-flat-delta-evidence.json`.

Reproduce with `tools/diag/c31-flat-delta/build.py OUT`, after building `mochid`
and `Mochi.Foot.FlatSavedDelta` with six Lean threads. `OUT/check --tiny` runs the
small differentials. `--prepare-parent STORE PAYLOAD` writes a diagnostic parent
map and its `.files` companion; `--only saved-batch|saved-delta STORE PAYLOAD RESULT`
runs one builder and writes both complete outputs. Build `AppendSeed.lean` via
the script's optional source argument to make the genuine edit on a **new**
scratch copy; it refuses an existing output. `Oracle.lean` is the independent
loaded comparison. Heavy copy runs held both fleet memory locks and ran serially.

Gates integration: retain the existing `FlatSaved` and stamp layout. A valid
same-base table can be used directly. An older certified prefix can use the
existing `HeadTreeStamp.covers` binding (rather than `coversExact`, which rejects
append tails), `TabI.OK_extend`/`flatSnapshot_extend`, and then this updater.
Canonical path rows must also be preserved across the append. Publish the new
canonical payload/stamp through the existing writer. A hash match alone is not
a canonical-data proof. This change adds a pure producer only; daemon delivery,
client status and merged-head flags replay require their separate integration.

The first landing is 1310. Its read-stale report names concurrent changes 1300
(`FlatStore`) and 1302 (`Shell/Store`); the workspace was clean, then refreshed
to 1313 with no open files. On 1313, Gates's row payload carries explicit
`Option` line IDs. The diagnostic is updated to that codec and its negative-row
regression now prints `canonical=none saved=none`.

The encoding path also matters: `flatRowsAt` reads every graph again. New
`flatSavedRows_eq` proves that mapping the **complete canonical** saved map's
optional lookups gives exactly those old rows; `buildFlatSavedDelta_rows_eq`
gives that equality for the updater. Gates can encode this new result directly
without losing the gain to a second flatten. This proof is not for an arbitrary
sparse decoded map: pointwise `OK` alone does not certify a missing entry as a
negative answer. No existing writer or codec was edited here.

Revalidation on 1313: native 1,377/default 623/new module 458 jobs, all eleven
runtime suites, 9,466 old statements and 173 spec definitions with exact
meanings, standard axioms only, text gate 0, TCB 94/113 (a peer addition; no P5
TCB change). The 36 mixed cases also compare complete Option rows; all 5,760
causal checks still pass. Two fresh-process copy runs compare the actual codec
bytes from old `flatRowsAt` and new `flatSavedRows`: complete maps, paths and
1,579,345-byte row payloads match, rows SHA256
`7164b383a517a72c4867a3b213452ad6eeb7a73bb9d63bb635af5505be7744ce`.
Raw hashes remain unchanged; the new process peaks at 504,276 KiB. This is a
compatibility check, not another ABBA timing claim. The independent loaded
result above is reused for the same raw bytes and unchanged loaded core.

The independent negative-row serialization counterexample is recorded on
`C31-G7-flat-saved-negative` (board 1298). Its native round trip reports
`canonical=none saved=(some [])`; Gates owns that writer/reader fix. Diagnostic
parent-table payloads here encode only actual positive map entries, so they do
not repeat that conversion. Gates fixed the writer/reader schema in 1300; this
change confirms its regression case and leaves that ownership with Gates.
