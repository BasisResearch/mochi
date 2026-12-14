# Owned mapped read replies

The mapped daemon now serves P3's forge/search/special reads directly from `Rd` instead of the compatibility loaded state. Compact change rows do not expand line ops. Search blame shares one provenance index. A single pass over insertion edits builds an ownership index whose lookups preserve the first landed owner, including arbitrary duplicate edits. Bundle reuses metadata and document results. Its positive head-document cache is used only when `Rd.headIs == some tab.c`; every miss takes the original getter.

`RowsRead.rows_eq`, `OwnerLinear.build_get_eq`/`answerIx_eq`, `ForgeRead.acts_eq`/`actsCached_eq`, `SearchRead.acts_eq`, `RdMachine.planReadsMapped_eq`/`planReadsCached_eq`, `SpecialRead.reply_eq` and root `specialFootReplyMapped_eq` preserve the old answers and plans. There are 60 new proof declarations in this step, including the root wrapper; the JSON lists all names.

Assumptions are the existing `Rd.Agrees`, `st.Inv`, `RelF2`/`InvSnap` and `TabIFor` contracts where needed. Generic source/index equalities are unconditional. The cache proof uses the old `Inv.headIs` fact and never treats a historical landing as a merged head. The special wrapper needs only old `RelF2`. Existing theorem statements and Spec definitions are unchanged; only standard axioms are used.

The serial Cove pair uses the original immutable 16894 fixture, one frozen binary for both arms, pool1, and unchanged default caps. All 15 replies have successful canonical results and exact stdout/stderr; stores and original fixture are unchanged. **48 checks; mismatches 0.** A cap refusal fails the test. No independent wrong-byte defect was found.

| Request | Loaded seconds | Mapped seconds | Mapped child peak kB |
|---|---:|---:|---:|
|search-blame|3.156|5.221|855160|
|forge-changes|0.863|6.472|799624|
|forge-files|2.501|1.474|385340|
|forge-blame|0.644|16.382|1968824|
|forge-bundle|6.680|23.830|5322616|
|forge-tree|0.025|0.793|477780|
|forge-history|0.014|4.037|754024|
|forge-change|0.014|0.778|380100|
|forge-search|1.022|9.739|2023724|
|forge-histories|1.036|4.258|768928|
|cli-show-change|0.231|0.905|387552|
|headck|1.456|21.104|1307736|
|headck-stream|0.644|20.547|1271872|
|histories-path|1.014|5.881|730860|
|file-at|0.019|5.666|712480|

Peaks below include boot and the focused read sequence. Fork-shared pages make aggregate RSS different from aggregate PSS.

| Mode | Parent peak kB | Child peak kB | Aggregate PSS peak kB |
|---|---:|---:|---:|
|loaded|5536068|0|5533424|
|footprint|991480|5322616|5357757|

Prior attempts are retained, not counted as passes: the first focused pair had 7 cap differences (search blame/queued changes/bundle); the second had 2, both from bundle (30.013 s client cap,34.256 s actual server completion). The final one-pass index removes the remaining repeated grouping. Successful replies in every attempt were byte-identical.

Candidate gates: full 1458-job/default builds; all 13 default/loaded-hot/mapped-hot runtime suites; reuse/text0/TCB/board; P7 routes 158/0; snapshotU HTTP/native; publication 18/0; tiny 51-pair 274/0 and read 48/0. The inventory preserves 8529 old theorems and 173 Spec definitions exactly; all 618 added namespace proofs plus the root wrapper use standard axioms. Local receipts and frozen source/binary hashes are in `.lake/read3-gates`; raw Cove evidence is `.lake/read3-cove`.

This is a focused fix for the 32 owned baseline read cap differences, alongside1264's four claim/release differences. The full 64-difference baseline is not declared green until the fresh 51-row Cove rerun counts P7's resolve/raw/log/conflicts landings and gates' memory work. Loaded remains default. Several mapped routes and workers remain expensive; no 1.2x or 1 GB worker claim is made. Reference U remains mapped 162.968 s versus loaded 40.330 s (4.041x), pending the new full run.

Reproduce: `python3 tools/remote/read_replies_test.py --bin BIN --fixture COVE --flags-cache FLAGS --path 3rdparty/base64/README.md --cid 16894 --out NEW`. The test holds `/tmp/mochi-footcheck.lock` across both copied-store arms. Full row memory, canonical result checks, hashes, proof names and assumptions are in [C27-S4-P0-read-replies.json](C27-S4-P0-read-replies.json).

Fresh-head integration: official refresh to 1278 and then 1282 preserves all peer edits. The 1282 build passes all 1478 jobs and the default build; all 13 runtime suites and the complete regression gates pass again. Inventory preserves 8529 prior theorem statements and 173 Spec definitions exactly; all 747 added namespace proofs plus the root wrapper use standard axioms. Frozen source equality is checked after tests. The focused Cove numbers above remain the 1267 candidate; the fresh-head full matrix follows landing. Raw integration evidence: `.lake/read-head1282`.
