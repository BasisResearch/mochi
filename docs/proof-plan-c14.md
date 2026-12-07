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

**P5: the engine half is done; DeclS1 is open.** `Agent/Replay.lean` (the replay layer for any backend) and `Agent/Decls.lean`.
- Proved: `fpStale_iff` (footprint-stale is `DeclStale`) and `declFlags_ok` (the engine's flags are `FlagsOK`, and stale iff `DeclStale`). `land` reports `decl_stale`.
- Open: `DeclS1`, the graggle lemma that makes atom-level staleness declaration-level S1. It is stated as a `Prop` in `Decls.lean` and checked by brute force (`tools/decl_stale_check.py`, 0 counterexamples); the Lean proof is next.

**P4 is done, by a different route than planned.** Resolving after the landing re-creates the conflicted file under a new inode, and every in-flight workspace editing it then conflicts. So `land` resolves before the landing instead (`Agent/P4.lean`, `p4Rebase`).
- A theorem that both the workspace and `main` changed, with the same statement in base, `main` and workspace, is restored to the base text in the snapshot. `main` keeps the first-landed proof and no conflict arises.
- Proved: `p4Rebase_spec`, which says only such theorems change. The landing stays a snapshot plus merge (`landWith_runs`).
- Brute force: `tools/p4_race_check.sh` (random races of 2–6 agents on 1–4 theorems): `main` is always clean, and every theorem holds the first lander's proof.
- No new store command is needed.

**All agent commands are sequences of `mochi` commands on the store files** (`RunsAs`, `agent_runs`), so `agent_twin` covers everything.

## Order

1. P6 (queue).
2. P5 with the text provider (stale through the engine, then S1).
3. P4 (the brute-force resolution model, then the delete command, then the theorems).
4. C16 (the site) after C14.
