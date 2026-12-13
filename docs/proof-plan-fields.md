# C15c: typed merges for `lean-toolchain` and `lake-manifest.json`

Statements first, as in `proof-plan-lines.md`. The brute-force check of every
statement here is `tools/fields_check.py`; nothing below is proved before the
check agrees with it.

Landed as changes **45** (the kind, F1–F9), **48** (the two files' codecs),
**49** (the merge wired into landing), **50** (reading the whitespace Lake
writes) and **52** (the write path). Axioms throughout: `propext`,
`Classical.choice`, `Quot.sound` — no `sorry`, no `native_decide`. What is left
is listed at the end.

## What the task is

A toolchain bump or a dependency change should be **one structured change**,
and concurrent edits should merge **per field**:

- two agents bumping *different* dependencies merge cleanly;
- the same dependency to *different* revisions conflicts **on that field only**,
  leaving the rest of the manifest readable;
- the same dependency to the *same* revision merges cleanly (the line merge
  conflicts here: two concurrent inserts of equal text are two distinct line
  atoms with no edge between them, which is an order conflict).

## The kind: fields

A new Level A kind (`Mochi.Spec.Kind`), `Fields`, in `spec/Mochi/Fields/`.

An **op** assigns one field:

```
structure Op where
  id   : OpId          -- names the op, and the atom it writes
  key  : Key           -- a field path, e.g. ["packages", "batteries", "rev"]
  val  : Option Val    -- `some v` sets the field, `none` removes it
  past : List OpId     -- the ops the author had seen (as in Lines.Op)
```

`Key := List String` and `Val := String`: a field key is a path into the
document and a value is a leaf scalar, printed canonically (`"abc"`, `null`,
`false`, `12`). Nesting lives in the key, so packages are keyed by **name**,
not by position in the `packages` array; reordering the array is not a change,
and adding a package is adding fields under a fresh key.

The **document** is `Doc := Key → Option Val`: total, so no canonical-form
lemmas are needed and two documents are equal exactly when they agree at
every key (`funext`).

### Sequential semantics

`step o d` is total and deterministic: `d[o.key := o.val]`. Unlike a line
insert there is no placement choice, so the *only* nondeterminism in a merge
is the order of concurrent writes to the same key. That is what makes the
conflict per field.

### The serial specification

As for lines (`Lines.SpecDenotes`), with `respects` the hb-respecting orders
(`hb a b ↔ a.id ∈ b.past`):

```
Exec ops d        := ∃ l, l.Perm ops ∧ respects l ∧ run l empty = d
SpecDenotes ops d := Exec ops d ∧ ∀ d', Exec ops d' → d' = d
```

There is no second conflict class: fields have no analogue of a zombie,
because a set needs no context to be applicable.

### The view (the efficient representation)

Predicates on the op set, so the view is order-blind by construction and
every op is visible in it, as `Store.Graggle` is for lines:

```
structure Fields where
  writer : Key → Op → Prop      -- this op is in the set and writes this key
  live   : Key → Op → Prop      -- ... and no op on the same key saw it
```

`live` is the field analogue of a live line: an op is **overwritten** when
some op on *the same key* has it in its past. Derived:

```
value k v    := ∃ o, live k o ∧ o.val = some v
conflict k   := ∃ o₁ o₂, live k o₁ ∧ live k o₂ ∧ o₁.val ≠ o₂.val
Denotes d    := (∀ k, ¬ conflict k) ∧ ∀ k v, d k = some v ↔ value k v
Clean        := ∃ d, Denotes d
```

Two live ops with *equal* values are not a conflict: that is what makes two
agents bumping the same dependency to the same revision merge cleanly.

## The statements

Let `Hist ops` be the well-formed-history predicate: ids distinct, every
`past` entry an earlier op, and `past` downward closed (`Lines.Hist` minus the
clean-view and validity conditions, which a field assignment does not need).

All proved (change 45), at axioms `[propext, Classical.choice, Quot.sound]`
only — no `sorry`, no `native_decide`.

| # | Statement | Where |
| --- | --- | --- |
| F1 | `render_perm`: the view depends only on which ops there are. T2 for this kind: landing order is irrelevant. | `Fields/Main.lean` |
| F2 | `conserve`: every op of the set is `Reflected` in the view, as its live assignment or as one side of a field conflict. T4 for this kind: no edit is silently lost. | `Fields/Main.lean` |
| F3 | `denotes_iff_spec`: on a well-formed history, `render ops` denotes `d` **iff** `SpecDenotes ops d`. The field analogue of `graggle_iff_spec`: the structured view is exactly the serial specification, and a field conflict is exactly nondeterminism at that key. | `Fields/Main.lean` |
| F4 | `denotes_unique`: a clean view denotes one document. | `Fields/Main.lean` |
| F5 | `value_local`: the live ops at `k` are the live ops at `k` of `ops.filter (·.key = k)`. A field's value is a function of the ops **at that field**. | `Fields/Main.lean` |
| F6 | `conflict_local`, `value_restrict`, `conflict_restrict`, `mem_conflictKeys`: the conflicted keys are exactly the keys with two live ops that disagree, and restricting to any set of keys leaves the others' values and conflict status alone. "Conflicts on that field only". | `Fields/Main.lean` |
| F7 | `disjoint_clean`: if two op sets are clean and write disjoint key sets, their union is clean and denotes the union of their documents. "Two agents bumping different dependencies merge cleanly". | `Fields/Main.lean` |
| F9 | `sequential_clean`: a history where each op saw all the earlier ones is clean and denotes the sequential result, so this is not the trivial everything-conflicts kind. Plus `clean_applies`: on a clean view every op's assignment *is* the value of its field unless a writer of that field that saw it replaced it — the non-vacuous form of F2. | `Fields/Main.lean` |
| F8 | `fieldsMerge`: `render (l₁ ++ l₂) = join (render l₁) (render l₂)` with `join` the pointwise union, so the kind plugs into the Level D snapshot store (`Store.SnapStore`) and gets `head_eq_content`, `snap_eq_past` and the landing flags for free, as lines do. `fields_head`, `conflicted_iff`, `land_disjoint_clean`. | `Store/FieldsKind.lean` |

F3's proof rests on one lemma, which is also the reason downward closure is
needed:

> **`live_last`**: if `o` is live at `k` then some hb-respecting schedule of
> `ops` has `o` last among the writers of `k`; and conversely the last writer
> of `k` in any schedule is live at `k`.

The forward direction places `o`'s causal future after everything else: no
writer of `k` is in that future, because `past` is downward closed, so a
transitive sighting of `o` is a direct one. The converse is immediate. F3
follows: every live value at `k` is realised by some schedule, and every
schedule's value at `k` is some live value, so uniqueness over schedules is
agreement among live ops.

## The two files

`spec/Mochi/Fields/Lake.lean`, over the forge's JSON (`Forge.Json.J`, whose
`parse_enc` is already proved). Checked in `Fields/LakeTests.lean`.

- **`lean-toolchain`** is one field, `["toolchain"]`, holding its single
  non-empty line (`leanprover/lean4:v4.34.1`). Stated on the file's *lines*,
  which is how the store already holds a file, so no `String.trim` reasoning
  is needed. A toolchain bump is one op on one field, so two different bumps
  conflict on that field and identical bumps do not.
- **`lake-manifest.json`** flattens to `["version"]`, `["packagesDir"]`,
  `["name"]`, `["lakeDir"]`, `["fixedToolchain"]` and
  `["packages", <name>, <attr>]` per package (`url`, `type`, `rev`,
  `inputRev`, `subDir`, `scope`, `manifestFile`, `configFile`, `inherited`).
  Keying by `name` is what makes concurrent dependency edits independent:
  reordering the `packages` array is not a change, and adding a dependency is
  adding fields under a fresh key. A field value is a scalar's canonical JSON
  text (`"abc"`, `null`, `false`, `12`).

Proved (all at `[propext, Classical.choice, Quot.sound]`):

| # | Statement | Where |
| --- | --- | --- |
| L1 | `toolchain_roundtrip`: the lines of a toolchain field read back as that field; `toolchain_fields_lines`: the field a `lean-toolchain` denotes is one of its non-empty lines. | done |
| L2 | `ofJson_toJson`: a well-formed manifest prints to a JSON that reads back as the same manifest. With `parse_enc`, `manifest_roundtrip`: what a manifest prints to parses back to it, so **its fields are unchanged by printing**. | done |
| L5 | `printFields_denotes`: what `printFields` writes is a manifest whose document is exactly the one asked for (`ofFields` untrusted, checked by reading back). | done |
| L4 | `wsEqB_sound`, `manifestOfFile_wsEq`: a manifest read from a file Lake wrote comes with the certificate that the file is that JSON with whitespace inserted only outside string literals. | done |
| L3 | `ofJson_wf`: everything a parse produces is well formed (values canonical, no top-level `packages` entry, every package's `name` attribute matching the key it is filed under), hence printable. `manifest_reparse` composes L2 and L3: a manifest read off a file prints and reads back with the same fields, so reformatting and reordering `packages` do not change the fields. | done |

### Reading the whitespace Lake writes (done)

`Forge.Json.parse` reads exactly what `J.enc` writes, with no whitespace: it
was built to invert the encoder. Lake writes `lake-manifest.json`
pretty-printed, one field per line. That is read by an untrusted-but-checked
step, as the line diff keeps `lcsPairs` untrusted and checks it with
`validPairs`:

- `minify` strips whitespace outside string literals. **Nothing is proved
  about it**; it only proposes a candidate for `parse`.
- `WsEq .out a b` says `b` *is* `a` with whitespace inserted at positions
  outside string literals — five constructors over a three-valued `Mode`
  (outside a literal, inside one, inside just after a backslash). That is the
  whole meaning of "insignificant whitespace".
- `wsEqF` decides it with fuel, and `wsEqF_sound` / `wsEqB_sound` are the
  obligation.
- `manifestOfFile cs` parses `minify cs` and returns the manifest **only** if
  `wsEqB (J.enc j) cs`, so a reading carries a certificate
  (`manifestOfFile_wsEq`: `∃ j, WsEq .out j.enc cs ∧ ofJson j = some m`). A
  `minify` bug can therefore only make the typed layer decline; it can never
  merge a value the file does not hold.

Checked in `Fields/LakeTests.lean` on Mochi's own `spec/lake-manifest.json` as
Lake wrote it, on a pretty-printed manifest with dependencies, and on the cases
that must *not* pass: whitespace inside a value is kept, so `"a b"` and `"ab"`
stay two documents, and `wsEqB "{\"a\":1}" "{\"a \":1}"` is false.

## Wiring it into landing (done)

The store keeps those two paths as **line files**, as it does today: the
registry's path dispatch (`Impl.repoKind`: the tree at `[]`, lines elsewhere)
is relied on *definitionally* by about a hundred path case-splits across the
implementation, the forge and the fast store — adding a third case there makes
`repoKind (k :: ks)` stop reducing, so every one of those proofs needs a
`head ≠ …` side condition. That is a cross-cutting change for another task,
not this one, and `docs/architecture.md` already plans the right version of it:
`.gitattributes` chooses the file kind, so `kindOf` becomes a function of the
**tree**, not of the path. `fieldsKind` is ready to be selected that way
(`merge=fields`). Reported to the lead.

Until then the typed verdict is **derived data** beside the landing, exactly as
the Lean facts are (`Facts/Land.lean`): a function of the change's base, of
`main` as it lands on, and of the workspace, reported in the landing and in the
event log, and never silent.

- `Fields/Three.lean`: `hist3 b h n` is the field history of a three-way merge
  — one change setting every base field, then two concurrent changes, each
  setting the fields its side changed (`diffKeys`), both having seen exactly
  the base. The merge is then the kind's own `conflictKeys` and `docOf` on that
  history: **nothing reimplements the merge**.
- `Impl/Agent/Cli.lean`: `typedKind` picks the two basenames, `typedFields`
  reads a file's fields (`Lake.toolchainFields`, `Lake.manifestOf`),
  `fieldStatus` builds the three documents and runs the kind, and `withFields`
  reports the result beside `stale`, `conflicted` and the proof gate.

| # | Statement | Where |
| --- | --- | --- |
| W1 | `hist3_hist`: the three-way history is well formed, so `fields_iff_spec` applies and the reported verdict **is** the serial specification of the two sides' edits. Order independence (F1) and locality (F5, F6) then say the report does not depend on who landed first and names only the fields that really disagree. | `Fields/Three.lean` |
| W2 | `withFields_all`: the typed report says and records, and never writes to the store, so `land_runs` still holds — `mochi land` is still exactly `mochi snapshot` + `mochi merge` on the store files. | `Impl/Agent/CliProof.lean` |
| W3 | A field conflict *flags* the landing (exit 3, a `field_conflict` event, `field_conflicts` in `--json` with both sides' values) and never blocks it (G5). A typed file that does not parse is reported in `field_unparsed`, and the lines merge stands. | `Impl/Agent/Cli.lean` |

Behaviour, end to end (`tools/fields_land_test.sh`, on manifests in the layout
Lake itself writes): two agents bumping different dependencies both land clean
— no field conflict, and no line conflict either, since Lake puts one field per
line — and `main` ends with both bumps. The same dependency to different
revisions reports that one field with both revisions and no other field.
Identical bumps report nothing even though the lines kind conflicts (two
concurrent inserts of equal text are two atoms), which is the case where the
typed verdict tells an agent the conflict is not real. Two different toolchain
bumps conflict on `toolchain`; a toolchain bump and a dependency bump do not
conflict at all.

### The write path (done)

A merge produces a *document*; writing it back needs the grouping that
`Manifest.fields` undid. `ofFields` does it and is **untrusted**:
`printFields` prints the grouping, reads it back with `manifestOf`, and returns
the text only if the two documents agree at every key either mentions
(`agreeOn`). `printFields_denotes` is then unconditional — a grouping bug can
only make the write decline:

> `printFields fs = some cs → ∃ m, manifestOf cs = some m ∧ ∀ k, m.fields.lookup k = fs.lookup k`

`mochi land` reports it as `field_merged` for each typed path some side changed
whose fields merge cleanly, so a resolver writes that text instead of redoing
the merge.

### What is left (reported to the lead)
1. **The content in the kind**: `kindOf` as a function of the tree, so
   `lake-manifest.json` is *stored* as fields and `Store.fields_head` governs
   its content directly. Then a field conflict is the file's only conflict,
   and the lines kind stops seeing those two paths at all.

## Closing C15c (plan, multilean, 2026-12-09)

Checked on head (change 201): `tools/fields_check.py` passes (110,453 histories, 0 bad),
and F1–F9, L1–L5 and W1–W3 are proved. The board's done-when asks for merges that *are*
field-wise. Today the stored file is still merged as lines, with the field verdict
reported beside it. The difference shows in three cases:

- two agents bumping different dependencies: lines merge cleanly already (one field per
  line), as the verdict says;
- the same dependency to different revisions: lines conflict on that line, and the
  verdict names that one field;
- **identical bumps**: lines conflict (two concurrent inserts of equal text), but the
  verdict is clean, so an agent has to resolve a conflict that isn't real.

The remaining work makes the stored result follow the field merge. Two ways (C15c-D1):

- **(a) The content in the kind**: `kindOf` from the tree (`.gitattributes`,
  `docs/architecture.md`), with the two paths stored as fields. This is the right end
  state, but it is cross-cutting: about a hundred proofs case-split on the path dispatch.
- **(b) A typed resolution at landing** (recommended): when a landing's only line
  conflicts are on `lean-toolchain` or `lake-manifest.json` and the field merge is clean
  (`field_merged`), `mochi land` resolves them with the `printFields` text, recording the
  resolution like any `mochi resolve`. A field conflict still flags the landing and names
  only that field (W3). New statements, brute-forced first: the resolved file denotes
  exactly the field merge (`printFields_denotes` with W1), and nothing else in the landing
  changes (a weakened W2: land is snapshot + merge + this resolution, and the resolution
  touches only typed paths whose field merge is clean). Tested end to end by extending
  `tools/fields_land_test.sh` with the identical-bump case, which must then land clean.

### The resolution's statements (done, multilean, 2026-12-10)

Both (b1) and (b2) of C15c-D1 write the field merge's text over a typed path's line
conflict. What they write is now stated and proved, in a new file, with nothing on the
landing path or in the client changed (`spec/Mochi/Fields/Resolve.lean`, standard axioms):

- `resolvedText p ops`: `mergedText` checked by reading it back with `typedFields`, the
  reader the landing uses, and comparing at every key (the `printFields` pattern: a
  printing bug can only make it decline, and then the line conflict stays for an agent).
- `resolvedText_spec`: the written text, read back, denotes the serial specification of
  both sides' field edits (`SpecDenotes (hist3 fb fh fn)`, through W1 and `docOf_spec`).
- `resolution`, with `resolution_paths`, `resolution_text` and `resolution_some_iff`: a
  landing is resolved only when every conflicted path has a checked text, and then exactly
  those paths are written, each with its text. A field conflict, an unparsed typed file or
  a conflict on any other path leaves the landing as it is today.
- Checks in the file: identical bumps resolve to the bump, different dependencies to both
  bumps, the same dependency to different revisions has no text; the same for toolchains.

Brute force: `tools/fields_resolve_check.lean` (run from `spec/` with
`lake env lean --run`): random three-way merges of manifests (packages added, dropped,
bumped, the version changed, revisions with spaces and escaped quotes) and toolchains,
each side printed and read back as the landing reads it, against an independent oracle
(per key, the side that changed it, else the base). 8 seeds × 20k: 143,724 clean merges
(43,135 of them identical edits), every one resolved to a text that reads back to the
oracle at every key; 16,276 conflicted merges, none resolved; 0 bad. A wrong oracle (the
base's value where a side changed it) fails 1,135 of 2,000.

Left: wiring. (b1), in `mochi land` on the server, waits on C27-M (it changes runAOn's
land and resolve); (b2), a follow-up resolve from the client, needs no server code.

### The client's typed follow-up resolve (done, C15c-D1 (b2), C15c-D2 (A), multilean, 2026-12-10)

`mochi land --remote` (text mode) now resolves typed conflicts that are not real. When a
landing is flagged and every `conflicted:` path is `lean-toolchain` or
`lake-manifest.json`, the client checks out a temporary workspace on `main` (which writes
every side of a conflicted file under `.mochi/conflicts/`), removes it, and, if every side
reads to the same fields as the workspace's own file, runs `refresh`, writes its own files
back and `resolve`s the file items with the landing. Lake's layout is kept (the
workspace's own bytes). Anything else is left as an ordinary conflicted landing;
`MOCHI_TYPED_RESOLVE=0` turns it off, and `--json` callers get `field_merged` as before.
No server code changed.

Why the sides and not the reply: the plan was to re-send the land request with `--json`
(an idempotent retry) for `field_merged`, but the server's retried reply carries no field
report (C15c-R2), and no other request gives a file's base version.

Statements (standard axioms):
- `Fields/Merge3.lean`: `docOf_hist3`, the merge in closed form (at each key, the head's
  value where the head changed it from the base, else the workspace's), which is
  `fields_resolve_check`'s oracle; `docOf_hist3_same`: two sides denoting the same document
  merge to it whatever the base.
- `Fields/ResolvePlan.lean`: `planSides_spec` (exactly the conflicted paths are written,
  each with the workspace's own bytes, reading to the same document as every side) and
  `planSides_merge` (for any two sides and any base, the field merge is the written file's
  document). The reply route for (B), `plan_paths`, `plan_reads` and `plan_mine`, is proved
  and kept for when C15c-R2 is fixed.

End to end: `tools/fields_resolve_remote_test.sh` (local `mochid`):
- identical manifest bumps resolve, main keeps Lake's layout, nothing is left open and the
  temporary workspace is gone;
- identical toolchain bumps resolve;
- the same dependency to different revisions, a typed conflict together with a Lean
  conflict, `MOCHI_TYPED_RESOLVE=0` and `--json` are all left open.

`tools/remote_test.sh` and `tools/fields_land_test.sh` still pass. Agents get it with the
next client release (`mochi upgrade` after a deploy).

## C15d: the board, `coord/tasks.json`, merged per task and field (multilean, 2026-12-10)

Concurrent board edits were the most common line conflict on `main` and leave it with
several heads (C27-P2). The board is now a typed file like the two Lake files.

- **Reading** (`Fields/Board.lean`, `readBoard`): the board's layout (`json.dumps(d,
  indent=1, ensure_ascii=False)`) is split into tasks and fields, keeping each value's raw
  text; a file is read only if it prints back as the same bytes (`readBoard_print`), so the
  merge never changes how a value is written, and any other layout is merged as lines.
- **Fields**: key `[id]` (the task is there) and `[id, name]` (the value's text), merged
  three-way against the landing's base. `boardMerge_merged`: a merged board reads back as
  itself, its fields are `docOf (hist3 …)` at every key (C15c's merge, `docOf_hist3`), and
  it keeps main's and the workspace's task orders as sublists (`mergeSeq_sub`,
  `mergeSeq_mem`; main's new tasks first at a shared place). `boardMerge_conflict` and
  `boardMerge_conflict_of`: a conflict is exactly a field both sides changed, differently
  (as the lead asked: same-field edits still conflict). A task deleted on one side and
  changed on the other is never merged; a side that moved a task or field declines.
- **Wiring** (no signature changed, so the hot-path copies use it as is): `typedFields`
  reads the board; `fieldStatus` takes it only when both sides changed it, and adds the
  board's merge to `field_merged`; `withFields` names a conflicted task and field without
  their text and, for a conflicted landing, prints `field merge: P merges cleanly by field`.
- **Client** (`Main.lean`, `typedFollowUp`): the reply route. When the text reply says every
  conflicted path merges cleanly, the client asks for the same landing as JSON (an
  idempotent retry with the input it landed with), `plan`s the files from `field_merged`
  (`plan_paths`, `plan_reads`, `plan_mine`), then refresh, write, resolve. The sides route
  (identical edits) is the fallback.

**Needs C15c-R2**: a retried land reply carries no field report today, so until mochid2's
fix lands the reply route declines and a board conflict stays open as before (the reply
still says it merges cleanly, and `--json` carries the merge). With the retry report
simulated in a throwaway copy, `tools/board_land_test.sh` resolves the two-new-tasks case
by the reply route, and main's board is the merge.

Checks: `tools/board_merge_check.py` (8 seeds' worth: 4 × 5,000 merges, 0 failures; edits
to different tasks always merge unless a side moved something; same field: always a
conflict; mutants without the base, ignoring the workspace's order, or taking the
workspace's side of a conflict fail), and `--lean` runs the Lean merge on the same cases
(300 cases, identical verdicts and texts). On the afternoon's real conflict, 244 and 246
merge and 244 and 245 conflict on C27-M's detail (both appended to it). On a copy of the
real board a merged landing took 0.6 s (a plain one 0.2 s). `tools/board_land_test.sh`,
`fields_resolve_remote_test.sh`, `fields_land_test.sh`, `remote_test.sh` and
`agent_workflow_test.sh` pass.

### Two appends to one field (C15d-D1 (B), done, multilean, 2026-12-10)

The lead's choice: when both sides changed a text field only by appending to the base's
text, it merges as the base, then main's addition, then the workspace's; any other edit of
one field on both sides still conflicts. On the raw text of a JSON string: the base's text
without its closing quote is a prefix of both sides' (escaping is per character, so the
additions split between characters), and the merge is that prefix, main's addition, the
workspace's, and the closing quote. The merged board is read back like every merge, so the
field is one JSON string.

`Fields/Board.lean`, beside the merge without appends, whose statements are unchanged:
`appendL_spec` (the merged field is `B ++ hs ++ ns ++ "\""` where the base is `B ++ "\""`,
main's `B ++ hs ++ "\""`, the workspace's `B ++ ns ++ "\""`, both additions non-empty),
`boardMergeA_merged` (reads back as itself; where both sides changed a field its value is
that append merge, which exists; everywhere else `docOf (hist3 …)`; both task orders kept),
`boardMergeA_conflict` and `boardMergeA_conflict_of` (a conflict is exactly a field both
sides changed, differently, and not by two appends). `fieldStatus` uses `boardMergeAText`
for the board's conflicts and its merge.

Checks: `board_merge_check.py` with the rule (the oracle works on decoded strings, so
escapes in the additions are checked): 20,000 merges, 0 failures; mutants without appends
or with the workspace's addition first fail. On the afternoon's real conflict, 244 and 245
(both appended to C27-M's detail) now merge, main's addition first.
`tools/board_land_test.sh` gains the two-appends case (`--json`'s `field_merged` is base +
one's + two's, with a quote and a non-ASCII character in the additions).


**A board without its final newline (multilean, 2026-12-10).** Change 260 wrote the board
without its final newline (valid JSON, otherwise the exact `json.dumps(indent=1)` layout).
`readBoard` reads exactly that layout, newline included, so from 260 on every board landing
declined the typed merge ("did not parse as a typed file; merged as lines"; 262 showed it).
The server now adds the newline before reading a board (`boardNL` in `Impl/Agent/Cli.lean`,
in `typedFields` and the merge's texts), so the statements above apply to the normalized
texts and the merged board gets its newline back; `readBoard` and its statements are
unchanged. `tools/board_land_test.sh` case `nonl` (fails on the previous binaries).

### One file per item (C27-R-boardsplit, claude-s4p8, 2026-12-11)
**2026-12-13: the switch landed as 827, and it raced.** Four board edits
landed from bases that still had the single file (824 codex-s4p3, 825 and 829
gates, 831 codex-land-profile). A landing that removes a path it has not seen
edited drops those lines, so Mochi raised `F1518033 dropped edits`, whose
settlement -- "put them back into `coord/tasks.json`" -- names a path the
migration deletes. Changes 833 and 837 put 824's and 825's lines back into the
item files (the assembled board was then byte for byte the board as 826 left
it), which does not settle the conflict, and by then 829 and 831 had dropped
too. The owners have since re-applied all four into the item files themselves
(`C27-S4-P0`, `C27-R-writelane`, `C27-R-childcap`, `C27-R-land-profile` all
carry their text on main, re-worded in two cases), so **no board content is
lost**; what is left is the open marker. A dropped-edits conflict on a path
that main no longer has cannot be settled by any resolve, because every
settlement writes that path: that is a daemon gap, and it is on the board as
`C27-R-dropped-gone` for mochid2. The lesson for the next migration that
removes a shared file: it needs a window in which no agent holds an unlanded
edit to it, or a daemon rule that lets the lines be settled under their new
paths.


Root cause of the evening's freeze: every agent edits the board, so
`coord/tasks.json` was the one path the whole fleet wrote. The typed merge
above handles concurrent *line* edits, but a landing that re-creates the file
from an old base leaves a **tree** conflict on it, and one unresolved conflict
on a base refuses every later landing (`Agent.undecided`) — for hours, for
everyone.

The board is now **one file per item**, `coord/tasks/<ID>.json`, each holding
one task **in the board's own layout** (`json.dumps([task], indent=1,
ensure_ascii=False) + "\n"`, `tools/board.py`). Nothing in `Fields/Board.lean`
changes: a one-task board is a board, so every item file is read per task and
per field, with the same statements. The only change in `spec/` is the path
test `Impl.Agent.Cli.isBoard`, which now also matches `coord/tasks/*.json`
(a definition, no theorem mentions it; the hot and footprint paths and
`Fields.ResolvePlan.isTyped` take it from there, and all of them build
unchanged).

- **Order**: each item file carries an `"ord"` integer, written last so the
  task's own fields keep their bytes. `assemble` sorts by `(ord, id)` and drops
  `ord`, so the assembled board is byte-for-byte the board the dashboard, the
  renderer and the forge already read. A shared order file would be a hot file
  again; two agents picking the same number is harmless (ties break by id).
- **Never stored assembled**: Mochi lands every file in a workspace
  (`Impl.Cli.skipDir` skips only `.mochi`, `.git`, `.lake`), so `coord/render.sh`
  assembles into a temporary directory and `coord/tracker.py` calls
  `board.assemble`.
- **Checks**: `tools/board_split_test.sh` — the migration is lossless
  (185 items, assembled byte for byte) and idempotent, the order survives, a
  new item lands by its `ord`, `check` catches a misnamed file, a repeated id,
  another layout, two tasks in one file and a missing `ord`, and the rendered
  fleet page is identical (109,526 bytes). `tools/board_land_test.sh` — its
  six single-file cases still pass, plus four per-item cases on a local
  mochid: two agents on different items and two agents *adding* items are
  clean (what froze the fleet), two appends to one item's `detail` are
  field-merged in that item's own file, and the same field of one item on both
  sides is a field conflict naming the task and the field.
- **Not fixed by this**: `undecided` still refuses a landing whose base
  carries any conflict it does not name, so a tree conflict on one item file
  would still block the fleet (one file, not the board). That rule is
  C31-G11's, not this change's.
