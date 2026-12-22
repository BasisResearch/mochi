# Proof plan C14: P4, P5, P6 through the landing engine

Kiran, 2026-12-06, via the lead:

- P6 is a claimable work queue: agents claim and release `sorry` obligations, through the landing engine.
- Lean facts (C17, m1-search) will come from Lean's elaborator run in-process inside Mochi, not from lean4export.
- Design P5 against that interface: declaration ids, elaborated statement hashes and deps.

The same rules as every proof task apply (`docs/proof-plan-lines.md`): brute force first, statements before proofs, no `sorry`, `axiom` or `native_decide`.

## The facts interface

P4–P6 are written against one interface, a function of a file's content:

```
structure DeclFact where
  id : Name            -- the declaration
  stmt : Hash          -- elaborated statement hash
  value : Option Hash  -- body hash for definitions (unfolding matters); none for theorems (proof-irrelevant)
  deps : List Name     -- declarations it uses, unfoldings included
  sorry : Bool         -- uses sorryAx
```

`factsOf : View → List DeclFact` is a provider.

- The first provider is C9's syntactic index (`Search/Lean.lean`). The id is the qualified name. The statement is the declaration's text up to `:=`, the value is the whole text for definitions, deps are the `Uses` edges, and `sorry` is `HasSorry`.
- The elaborator provider (C17) replaces it with no change to what follows. Every theorem below quantifies over the provider.

## P6: obligations as a claimable work queue

- **An obligation** is a declaration on `main` with `sorry = true`. Its key is `(id, stmt)`, so a statement change makes a new obligation.
- **A claim or a release** is a landed change with no edits, made by the proved `merge-heads` command with intent `claim O` or `release O`. It goes through the landing engine and the store protocol, and needs no new store command.
- **The queue** is a function of the log. For each open obligation, its holder is the agent of the last claim, unless a release by that agent follows it.
- **Commands:**
  - `mochi obligations [--json]` lists the open obligations and their holders.
  - `mochi claim O --workspace WS` refuses if another agent holds `O`. The check and the landing happen in one process under the store lock, so claims are first-come.
  - `mochi release O`.
  - Landing a proof that removes the `sorry` closes the obligation: it is no longer in the facts.
- **Theorems:**
  - (a) The listed obligations are exactly the declarations with `sorry` in `main`'s content (provider-relative).
  - (b) The queue is a function of the log.
  - (c) A successful claim leaves `O` held by the claimant.
  - (d) At most one holder per obligation.
  - (e) `claim`/`release` are `mochi merge-heads` on the store files, so `agent_twin` covers them.

## P5: declaration-level read sets

- **A change's declaration read set** is the deps of the declarations it writes, in its own view.
- **A landing's declaration writes** are the declarations whose fact (`stmt`, and `value` for definitions) differs between `main` just before and just after it. These are computed when the landing happens, from the provider.
- **Through the engine:** each change is mapped to a footprint change over a registry whose paths are declaration ids. Its writes are its declaration writes, and its reads are its declaration read set. The indexed landing engine runs on the footprint changes, unchanged and with the same proofs.
- **Theorems:**
  - (a) `FlagsOK` for the footprint repository: decl-stale iff some landed change the change had not seen changed the fact of a declaration it reads.
  - (b) S1 at declaration granularity. If a landing is not decl-stale, every declaration it reads has the same fact on `main` as in its causal past. This uses `serializable` on the footprint repository, plus the fact that a declaration's fact on `main` changes only at landings that write it.
- **The text provider is sound at the line level** (brute force, `tools/decl_stale_check.py`). A declaration is a contiguous block of line atoms. An unseen op set that neither deletes nor anchors an insert on any of its lines leaves the block identical on a clean `main`. There are 0 counterexamples in about 12,000 untouched cases, and the check fails if either half of "touches" is dropped. This is what lets the syntactic provider compute declaration writes from a change's own ops, without diffing whole views.

## P4: proof-irrelevant merge

- **A conflict at a Lean file is proof-irrelevant** when all of the following hold:
  - every unclean region lies inside the proof body of a theorem;
  - the theorem's statement lines are untouched by the conflicting changes;
  - each side's version of the theorem has the same elaborated statement (provider `stmt`).
- **Resolution:** `land` lands a resolution change on all heads. It keeps the first-landed side's proof and deletes the other sides' proof lines (line deletes, so line identity is kept). It goes through the engine and is recorded with intent `p4: kept change K's proof of T`.
- **Theorems:**
  - After it, the file is clean.
  - Every theorem's statement fact is the one both sides had.
  - The kept proof is exactly one side's proof lines.
  - It never fires on a definition or on a statement change, which remain conflicts for the resolver.
- **Brute force first:** a resolution model over random racing histories in the graggle model.
- **New store command:** the resolution needs a change made of explicit line deletes. That is a new store command, with the same layers as `merge-heads`: `Built`, `CliIO`, `twinStep`, and `runC_refines`.

## Status (2026-12-06, m1-forge)

**P6 is done.** `Agent/Queue.lean` and the `obligations`, `claim` and `release` commands.
- Proved: `mem_obligations`, `textFacts_sorry`, `holder_snoc_claim`, `holder_snoc_release`, `queue_store` (claim/release are `merge-heads` on the store files), and `agent_runs`/`agent_twin` cover the queue commands.
- A claim checks the new holder on the reloaded store before it reports success.
- Tested: four parallel claims, of which exactly one wins.

**P5 is done.** `Agent/Replay.lean` (the replay layer for any backend) and `Agent/Decls.lean`.
- Proved: `fpStale_iff` (footprint-stale is `DeclStale`) and `declFlags_ok` (the engine's flags are `FlagsOK`, and stale iff `DeclStale`). `land` reports `decl_stale`.
- **The first statement, `DeclS1`, is false.** In `tools/decl_stale_cex.py` (found by the DeclS1 prover track) a well-formed history has unseen ops that touch none of a declaration's live lines, yet a line enters the declaration on `main`. It gets in through two lines that the change's past deleted. The random histories of `tools/decl_stale_check.py` were too small to produce this, so its "0 counterexamples" was weak evidence.
- **The fix:** the read set is the declaration's span, meaning its lines plus every line, live or deleted, that its snapshot's serial order puts between its first and last line (`spanIn`, `spanOf`). `land` now uses spans.
- **Proved:** `declS1Span : DeclS1Span` (`Agent/DeclS1.lean`), the corrected statement with the span taken in `S`'s graggle (lines `Reach`-between the declaration's ends).
  - Brute force first: `tools/decl_span_check.py` targets the counterexample's shape (dead lines inside the block, unseen inserts anchored on them, unseen deletes of neighbours), with histories up to 30 ops. Over 8 seeds × 100k histories, the plain version fails 2,695 times in 923,430 untouched cases; the span version never fails in 889,721.
  - Route: `hist_sub` (H4), then `ds_inv` (whatever `H` orders between the ends is in the span, proved by adding the unseen ops one at a time), then liveness (`ds_alive_H`, `ds_alive_S`), then `eq_of_pairwise`.
  - **`land`'s span covers the hypothesis:** `inSpan_spanIn` shows that, for a history `S` with `placeRun S [] = some st`, every line in `InSpan S X` is in `spanIn st.ids X`. Every graggle edge goes forward in `st` (`placeRun_hist`), so lines the graggle orders between `X`'s ends sit between them in `st`.
  - **Corollary `declS1_spanIn`:** `DeclS1Span`'s conclusion follows when no unseen op deletes or anchors on `spanIn st.ids X`, which is what `land` checks.
  - **Store level, proved** (`Agent/SpanStore.lean`, `Agent/DeclBlocks.lean`):
    - `spanOf` now reads `spanSafe` (`Decls.lean`). That is `spanIn` of `placeRun`'s order when a runtime check (`fwdOK`) confirms every graph edge goes forward in it; otherwise it falls back to every line the ops insert. So `spanSafe_covers` needs no assumption on the order of the ops, only which ops they are.
    - `mem_snap_past`: on every store the protocol reaches, a landed change's snapshot at a line key holds exactly `pastOps`, the op list `spanOf` reads (invariant `PastInv`). The snapshot is a well-formed history (`Good.histS`), and it is the `S` of `declS1_mem`, `DeclS1Span` with `S` given as a set.
    - `land_declS1_of_not_stale`: on a `Good` store, if the read set covers the span `land` reads and the landing is not decl-stale (`declFlags_ok`), the block is the same on `main`.
    - `fileDecls_contiguous` and `decl_block` (stated for any provider, `DeclsContiguous`): C9's declaration ids are a non-empty contiguous block of the file's lines, and those lines are the change's document (`fileLines_ids`).
    - `decl_same_block` puts these together end to end, over the fast store (`storeOf_srel`, `snapDoc_srel`).
  - **End to end, nothing assumed beyond `Good`/`SRel`:** `land_decl_same_block`. For a declaration of C9's index of `c`'s view, if the read set covers `spanOf st c D.path D.ids` and the landing is not decl-stale, `D`'s lines are the same block on `main`.
    - `liveFiles_path_unique`: paths are unique among a clean tree's live files (`pathOf_inj`). So `spanOf` (`spanOf_file`) and the provider (`fileDecls_path`) resolve the same file.
    - `land` now passes `M' = (mainOf st).filter (· != c.id)`, every other landed change by construction. It used to pass `dropLast`, which is the same list when `c` is last.
    - **The read set `land` computes covers those spans:** `declReads_written` (every declaration the change touches has its whole span in `declReads`) and `declReads_used` (every non-theorem those declarations use, too). Of a used theorem only its statement's span is read, since Prop is proof-irrelevant; contiguity of that statement prefix is part of what C17's elaborated statements replace.
    - What is left is the general link Forge also relies on (`serve_twin`): every fast store `mochi` writes satisfies `Good`, `st.Inv` and `SRel`.

**P4 is done, by a different route than planned.** Resolving after the landing re-creates the conflicted file under a new inode, and every in-flight workspace editing it then conflicts. So `land` resolves before the landing instead (`Agent/P4.lean`, `p4Rebase`).
- A theorem that both the workspace and `main` changed, with the same statement in base, `main` and workspace, is restored to the base text in the snapshot. `main` keeps the first-landed proof and no conflict arises.
- Proved: `p4Rebase_spec`, which says only such theorems change. The landing stays a snapshot plus merge (`landWith_runs`).
- Brute force: `tools/p4_race_check.sh` (random races of 2–6 agents on 1–4 theorems): `main` is always clean, and every theorem holds the first lander's proof.
- No new store command is needed.
- **Theorems both sides added** (2026-12-22). The base has no text to restore, so the workspace's copy is deleted (`addedHunk`). `addedHunk_context`: up to the theorem, both files are the same lines of the base. The merged file then has the same text at the same place whichever copy is kept, and what the workspace wrote after it can use it.
  - The change's own snapshot lacks the theorem, so that snapshot alone may not build. `main` does have it. The landing report names it in `p4_dropped`, and the `p4` event keeps the record. The dropped proof's text is not stored.
- **Statements are compared more strictly** (`stmtSig`), for changed theorems too. The old cut at the first `:=` took `(n : Nat := 0) : P` and `(n : Nat := 0) : Q` for one statement. A string, line comment, `let` or equations in the statement, or another command in the theorem's block, is now refused and conflicts as usual. The comparison is still of text: notation with a bare `:=` inside a statement is not detected.
- **`main`'s proof must have no `sorry`, `admit`, `native_decide` or `stop`** (`strong`). Before, `main`'s unfinished proof replaced a finished one. A macro that hides one of them is not seen; the facts gate checks axioms.
- `contested_spec`: every dropped proof has a declaration on `main` of the same name with the same statement and a `strong` proof.
- Research. A merge can be conflict-free by a syntactic criterion and still wrong, and correct merges can be rejected by it (Sousa, Dillig and Lahiri, "Verified three-way program merge", OOPSLA 2018, conf key `journals/pacmpl/SousaDL18`, doi 10.1145/3276535, p. 165:6-7), so P4 refuses what it cannot read. An incorrect merge costs more to correct than a conflict costs to resolve (Schesch et al., "Evaluation of Version Control Merge Tools", ASE 2024, `conf/kbse/ScheschFYRE24`, doi 10.1145/3691620.3695075, abstract).
- Tests: `smalllandprofile p4-semantics check` (merges and refusals on stores in memory, all P4 implementations compared). Cost: `tools/p4_semantics_bench.py`.
  - On the MBP under heavy load (300 theorems, medians of 5 processes; best times in brackets, which the load disturbs least): a file `main` left alone, 3.1 to 2.6 ms (2.0 to 2.0) and 9.7 MiB both; different theorems changed, 26.6 to 27.3 ms (18.6 to 18.2) and 11.4 MiB both; one theorem changed by both, 29.0 to 33.3 ms (22.5 to 24.0) and 11.8 MiB both; one added by both, 23.0 to 25.3 ms (17.9 to 16.8) and 11.6 to 12.3 MiB. These time the rule alone, not a landing.
- A landing that the old rule rewrote and the new one refuses is not recognised if it is retried after the server is upgraded, so it would land again.

**All agent commands are sequences of `mochi` commands on the store files** (`RunsAs`, `agent_runs`), so `agent_twin` covers everything.

## Order

1. P6 (queue).
2. P5 with the text provider (stale through the engine, then S1).
3. P4 (the brute-force resolution model, then the delete command, then the theorems).
4. C16 (the site) after C14.
