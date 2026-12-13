# Cold flags reconstruction before refresh

Owner: codex-s4p2. Parent C27-R-refreshcost remains active. Checked the board at fresh head904 and recorded the boundary in clean claim905. P6 owns stamped mapped footprint boot tables in `prepareFootprint`/`prepareFootTexts` (index, key/writer cells and text spans under `.mochi/footprint`). This change instead owns the loaded engine's independent `.mochi-flags` table: `rowsFor` calls `loadRows` before forking a refresh/conflicts/resolve planner when no kept table is available. The persisted table, its format, prefix validation and one-row extension already exist and stay unchanged. Mapped boot and P3/gates/P5/itemsc owner code are preserved.

The exact fixture is production main prefix804, the same full-checkout/no-edits refresh used for889: objects126,586,513 bytes, SHA256 `3e4d79c06e6ead94498ab6d457a2c0124ffc297576c5464a54928cb09f3e4497`; log44,093 bytes, SHA256 `05b8a8b6211dff2c3600f07597916dc49344605785a0f7752e34aee21ba236bd`; workspace enum-refresh,1,534 files, base804, empty reads. Each replay starts from a new local copy without a kept flags table, hot loaded mode, one planner, six Lean threads. Boot is outside request timing. No production store was replayed or modified.

The post889 diagnostic byte-array decomposition takes84.53s wall, peak4,576,552KiB: framing161ms, objects6,395ms, replay38,575ms (decode10,596, submit7,517, land20,462), writer index656ms, stale11,760ms and cleanliness22,846ms. This instrument materialises intermediate values and changes sharing; its phase sums are not an HTTP timing. The paired flag-only shortcut trial found only24,065->23,300ms for filter/isEmpty versus any; a no-read stale shortcut found13,803->10,559ms. Neither is selected. Many later tree-writing changes each cost0.45–0.50s to check the whole tree. A per-inode causal index trial had no groups large enough to benefit on the final head; it is not included. The remaining tree/graph computation is explicit remaining work.

The selected fix removes the object file's boxed byte-list/frame copies and repeated linear content-addressed object lookups from the cold flags loader. `loadRowsHashB` composes existing proved byte-array framing/decoding with `buildObjectsHash` and one exact object hash table shared by every flags replay step. Hash collisions and duplicate content retain the old acceptance/error behavior. It retains the same state replay, landing snapshots, hot writer index, stale/conflict algorithm, row order and full result. Both the daemon cold branch and offline `mochid flags-table` command select it; the latter retains the store lock.

Five new lemmas, all using only propext, Classical.choice and Quot.sound:

- `bootHashStep_eq`: the shared-cache step equals bootStep when each lookup equals the state's object lookup.
- `bootStep_objs`: every successful old step preserves the object store.
- `bootHashFold_eq`: maintaining that cache relation makes the entire replay equal the old fold.
- `loadRowsHashB_eq_B`: the new loader equals the existing byte-array loader.
- `loadRowsHashB_eq`: unconditionally, for arbitrary object/log bytes, the complete new result equals `loadRows ob.toList lb.toList`, including errors, state and ordered rows.

The helper cache premise is discharged by `objectHashCache_get` and preservation. The final equality has no provenance, clean-tree, valid-input or store-invariant premise. Existing Lean theorem statements and spec definitions are not edited; no new axiom or trusted implementation is added. Native checking covers328 cases: concurrent flagged edits, duplicate objects/records, missing objects, bad payloads and every truncation of either file; mismatches0. It compares errors, rows, complete checkpoint encodings and record logs. The proof additionally covers every internal state field. Linked-ELF checks verify both shell callers and the byte-array/hash replay chain.

First matched source904 HTTP pair (unchanged engine except this fix): baseline boot43.439s, cold108.595s, child43.596s, request152.255s; new boot36.731s, cold62.279s, child48.412s, request110.720s. Reply, all134 flags and unchanged objects/log bytes match exactly. Complete flag table SHA256 `241b736777053fa86a35691168dfdba704374109da9fa894d598969ffec59177`; reply SHA256 `9343ecd91fab323bbb0d35a24000ac3ded1d7eb8fbeecdc1782a777a110394a0`. Sampled individual parent peak9,736,140->9,252,448KiB (9.28->8.82GiB); children8,192,328->7,084,764KiB. Shared inherited pages mean RSS values must not be added. Both arms overlapped small native builds; quiet repeats follow rather than treating these shared-host samples as production guarantees. Loaded state memory and mapped rollout remain P3's scope.

Final integration checkout is fresh head910, preserving906 itemsc,907 mapped read timing and909 P3 mapped land sharing. Its runtime edit is only the flags loader import/call sites; `prepareFootprint`, `prepareFootTexts`, `ItemsC.lean`, planning/cap/lane/generation code and all Spec files are preserved. Validation and quiet-copy results are appended below before landing.


Quiet matched source904 repeat: baseline boot39.209s, cold105.996s,
child44.577s, request150.854s; replacement boot34.099s, cold62.017s,
child50.808s, request112.845s. Cold rebuild improves41.49%; the whole request
improves25.20%. The child is slower in these samples; this change makes no
child-speed claim. Parent peaks9,702,100->9,281,288KiB and child
peaks8,117,076->6,942,048KiB. Complete replies and all134-row tables are
byte-identical again, and both stores retain the exact seed bytes. The quiet
arms ran one at a time, without a memory-heavy proof gate or another production-copy job of this worker; small build/text checks ended during boot, before the
request. Shared-host variation remains.


The fresh910 integrated binary (`55418edd71cf927ad3f74883a17aed2b569de1801e7a7f60e224056c2e43f96a`)
passes the exact804 replay: boot40.753s, cold67.095s, child57.778s,
request124.890s; no replan/wait, batch none, no publication. Parent peak
9,277,232KiB (8.85GiB), child7,564,296KiB. Full reply, flag file and store
bytes again match. Offline `flags-table` on the stopped private copy also
matches all134 rows and leaves the store unchanged:75.59s wall,
4,634,980KiB peak (4.42GiB). The loaded engine still retains its full state;
this is not an under1GB memory claim.

The standard statement gate against pristine head910 passes:7,904 original
theorem statements and173 Spec definitions unchanged, meaning_exact true,
all changed/approved arrays empty. The five added theorems are exactly the
five listed above. Native/default builds, all five standard-axiom reports,
no_sorry_text0, TCB74/92 and both new/previous linked-caller checks pass.


All final runtime gates PASS: remote (DAEMON=1;42-command differential plus
forge-null and short/stalled/progressing body checks), retry, limits and crash
recovery. Native loader differential328 cases/1 flagged fixture/mismatches0.
Crash:60 edits,63 attempts,7 daemon kills,6 quiet checks; every acknowledged
landing is present exactly once. The gate summaries are in machine evidence;
original files are preserved except the intended shell/diagnostic/own-board
edits. This source landing closes only C27-R-refresh-coldflags. The broader
refresh task remains active: cold rebuilding still62–67s and the child44–58s
on this fixture. Machine evidence: C27-R-refresh-coldflags-evidence.json.


Implementation926 landed with only L926 stale through P5's concurrent915
Mochid Daemon/main read; no code, field or tree conflicts. Fresh head927
contains both source changes. Every old Mochi file (625 files, including this
loader) and the loader's complete217-module import closure are byte-identical
to the passed protected source; the original7904-statement/173-Spec gate is
reused by that exact source preservation. Only seven additional P5 library
modules and its shell transport were concurrent. No loader source change was
needed. The merged native1101/default build, all five standard-axiom checks,
text0, TCB74/92, both linked-call chains, all four integration suites and328
native edge cases pass again. Crash60 edits/60 attempts/2 kills/6 quiet checks;
every acknowledged landing appears exactly once.

Merged-head927 exact804 replay: boot36.507s (outside request), cold57.871s,
child45.903s, request103.807s, no wait/replan, no batch/publication. Full reply,
all134 flags and objects/log bytes match every earlier arm. Peak memory and
all raw gate summaries are in the revalidation entry of the evidence JSON.
The quiet matched comparison remains source904,106.0->62.0s cold and
150.9->112.8s whole; the merged number is a separate integration sample.
“Quiet” describes this worker's jobs; host-wide fleet load is uncontrolled.

Box-native Linux x86-64 binary:
`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-coldflags/mochid.revalidated927`,
SHA256 `f63fc9d09bcd2f56bcbed67a52c42b129f596b3af84183af715c16516cac3b83`.
This receipt resolves the stale read from current head with both owners' code
preserved. The broad refresh task remains active; rebuilding the flags still
costs roughly58–67s on this fixture.
