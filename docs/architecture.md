# Mochi architecture, top down

Companion to `design.md`, which covers the why and the literature. This file lays out the layers. Each layer has a Lean semantics and is related to the layer above it by a refinement theorem. Most of the value is in Levels A–D: the guarantees agents rely on, stated and proved against a high-level semantics. Levels E–G connect that to binaries and are on the back burner.

```
A   Histories        sets of changes; content = view of the op set       spec/Mochi/Spec/History.lean
A0  File kinds       generic serializable merge (Serial); graggles        spec/Mochi/Spec/{Kind,Serial,Lines}.lean
B   Landing          main log, CAS, read sets, staleness, gates          spec/Mochi/Spec/Landing.lean
B'  Facts            fact extractors; Lean proof gates P1–P6             spec/Mochi/Spec/Facts.lean, spec/Mochi/Facts/
C   Agents           workspaces, footprints, resolver loop, op log       (next)
D   Store            content-addressed objects, snapshots, pushout merge, WAL, cost, crash   (next)
E   API              request/response protocol; frontends are clients    (later)
F   L programs       mochid, mochi, mochi-fuse in con-agua's L               (back burner)
G   Binaries         x86-64 ELF (Kraken), AArch64 ELF (GDM), Mach-O       (back burner)
```

## What a file kind must guarantee, and what it cannot

**Order blindness and "every edit is visible" are cheap.** Any kind gets them by using the op set itself as the view, with everything a conflict. So they can't be the contract on their own: v1 of this file stated them as the laws, and those laws were near-vacuous.

The contract is `Serial.lean`, which is atom-level serializability:

- A kind is a sequential data type (`apply`). Each op declares the locations it reads (its context) and writes, and carries what it saw (happens-before).
- **Law:** ops that don't write each other's context commute. This is the honesty condition on footprints.
- **Schedule:** a listing of all ops that respects happens-before and never lets an op observe a concurrent write to its context.
- **Clean** means that some schedule runs; the result is what it runs to. Otherwise the file is a conflict, and the conflict is data.

Proved, with axioms only `propext`, `Quot.sound` and `Classical.choice`:

- `schedule_unique`: all schedules of the same ops give the same document (the swap argument, as in Mazurkiewicz traces and conflict serializability). So a clean merge is deterministic, whatever order changes arrived in.
- `denotes_unique`: a clean view denotes exactly one document.
- `sequential_clean`: a history where each op saw all earlier ones is always clean, and gives the sequential result. That rules out the trivial everything-conflicts kind.
- A clean result *runs every op*, each on a state that agrees with what its author saw. That is the meaningful form of "no silent loss".

**What can't be guaranteed in general:** that a clean merge is *semantically* right. Footprints are syntactic: one change renames a function and another adds a call to it on a distant line, and their footprints don't touch. Semantic conflict freedom is undecidable in general; Sousa et al. check it per merge by verification. Mochi stacks three nets, each catching strictly more:

1. **Atom-level serializability:** the kind's merge (above).
2. **Change-level serializability (S1):** read sets of files or declarations, so a clean textual merge over something the agent read is flagged as stale.
3. **The semantic gate:** build and tests, and for Lean, kernel re-checking. For "this Lean project still checks", the gate is complete.

**How Pijul compares.** Lines are graph vertices named by (change, index). Edges are labelled with the change that introduced them, and deletion relabels edges as dead. There are three kinds of conflict:

- **order conflicts:** live lines with no path between them, or a cycle;
- **deletion conflicts:** a "zombie" line with both live and dead edges, i.e. a concurrent insertion into deleted context;
- **name conflicts:** for files and directories.

Pijul's patches commute, so it is a CRDT, but nothing is mechanically proved. Its theory is Mimram & Di Giusto's pushout completion. Darcs's commutation-based theory had soundness and exponential-time problems.

In Mochi, graggles are the *efficient representation* of the lines kind. **The interesting theorem** is that the graggle render refines the generic serializable kind, which means Pijul's conflict classes are exactly the non-serializable cases. Our first graggle (`Lines.lean`) fails this: it lacks deletion conflicts, so a line inserted into a concurrently deleted block survives silently. The generic contract catches this. That's the point of stating the contract generically.

Related verified work: Gomes et al., *Verifying strong eventual consistency* (OOPSLA'17, Isabelle, RGA text CRDT); Burckhardt et al., *Replicated data types: specification, verification, optimality* (POPL'14); Attiya et al.'s strong list specification (PODC'16); Liang & Feng, *Abstraction for CRDTs* (PLDI'21).

## Lines kind: Pijul's graggles proved correct (done, 2026-11-15)

`Mochi.Lines.graggle_iff_spec` (`spec/Mochi/Lines/`, about 1,800 lines of proof, axioms only `propext`, `Quot.sound` and `Classical.choice`) states that, for every well-formed multi-agent history, the Pijul graggle is clean and flattens to `d` iff two things hold:

- there is no deletion (zombie) conflict;
- every serial explanation yields `d`. A serial explanation is any happens-before-respecting order of the ops, with each insert placed anywhere between its context lines, and deleted lines kept as tombstones.

So Pijul's order conflicts are exactly nondeterminism, and its deletion conflicts are exactly the zombie rule. The spec was found by brute force: the footprint and live-list versions were both refuted, and the second was refuted by a counterexample, `crossedAnchors`, that one of the provers found. The final spec was checked against 111,000 histories before and during the proof. The proof is split into `Proof/{Zombie,Sound,Swap,Exists}.lean`.

## Level A: histories (done, proved)

- `Change`: id, deps, edits (path plus a kind-specific op), read set, metadata (agent and intent hash).
- `view S p := (kindOf p).render (opsAt S p)`.
- `view_congr`: T2, the view depends only on which changes are in `S`.
- `view_conserves`: T4, every op of every change in `S` is visible.
- `InPast`: causal past through deps. `WF`: ids unique, deps closed.

## Level A0: file kinds

- `SeqType.toKind` (done, `Serial.lean`): the generic contract above.

- `Kind` is a structure: `Op`, `View`, `render`, `render_perm`, `Reflected`, `conserve`, and `Clean`.
- `Lines.kind` (done): a graggle given by predicates over the op set. An insertion names its neighbours and a deletion marks a line dead. A file is clean when its live lines have exactly one order consistent with the edges, passing through dead lines.
- `Fields.kind` (C15c, done, `spec/Mochi/Fields/`, `Store/FieldsKind.lean`,
  `docs/proof-plan-fields.md`): the typed merge for `lean-toolchain` and
  `lake-manifest.json`. An op assigns one field (`set k v`, or `none` to remove
  it); a field's live writers are those no writer of *that field* saw, and a
  field conflicts when two live writers disagree. `fields_iff_spec` is the
  field analogue of `graggle_iff_spec`: on every well-formed history the view
  denotes `d` iff every hb-respecting serial explanation does, so a field
  conflict is exactly nondeterminism at that key and nothing else is a
  conflict. Because the document is a function `Key → Option Val` and `step`
  is total, the only nondeterminism is the order of concurrent writes to one
  key, which is why a conflict belongs to one field: `value_local` and
  `conflict_local` make a field's value and conflict status functions of the
  ops at that field, `disjoint_clean` makes two changes over disjoint fields
  merge cleanly to both documents at once, and `clean_applies` is the
  non-vacuous conservation (every op's assignment *is* its field's value
  unless a writer of that field that saw it replaced it). `sequential_clean`
  rules out the trivial kind. Keying packages by `name` rather than by
  position is what makes concurrent dependency edits independent.
  The two files are `Fields/Lake.lean` (`manifest_roundtrip`,
  `manifest_reparse`, `toolchain_roundtrip`), and `Fields/Three.lean` turns a
  landing's three documents — the change's base, `main`, and the workspace —
  into one history (`hist3`, well formed by `hist3_hist`), so `mochi land`
  reports the conflicting *fields* of `lean-toolchain` and
  `lake-manifest.json` by running the kind itself (`Impl/Agent/Cli.lean`:
  `fieldStatus`, `withFields`; `withFields_all` keeps `land_runs`). The
  whitespace Lake writes is read untrusted-but-checked: `minify` strips it and
  `wsEqB` then checks the file against the canonical encoding of what was
  parsed, so a reading carries `WsEq` (`manifestOfFile_wsEq`) and a `minify`
  bug can only make the typed layer decline. The
  files' bytes are still merged by the lines kind: storing those paths *as*
  fields needs `kindOf` to be a function of the tree (the `.gitattributes`
  plan below), a cross-cutting change to the path dispatch of the
  implementation, the forge and the fast store. Evidence:
  `tools/fields_check.py` (111,453 histories, 0 mismatches),
  `Fields/Tests.lean`, `Fields/LakeTests.lean` and
  `tools/fields_land_test.sh` (the three behaviours against the view, the
  serial explanations, and the real `mochi` binary).
- Next kinds:
  - `Opaque`: a multi-value register, where concurrent writes leave several live versions, which is a conflict.
  - `LeanDecls`: declarations as atoms, which gives P4 (two proofs of the same pinned statement are not a conflict).
  - `Tree`: rename and move as ops on a directory graph.

## Level B: landing (done; S1 and P1 proved)

- `Repo`: `store` (append-only, G1) and `main` (the landing log, the only mutable state, G3).
- `Step`: `submit`, and `land`, which is a CAS append to `main` guarded by `deps ⊆ main` and the gate.
- `Stale r c`: a landed change that `c` did not see wrote a path that `c` read.
- `content_order_independent`: T2 at the repo level; the landing order of the same set is irrelevant.
- `serializable`: S1. If `c` is not stale, every path it read has the same content on main as in `c`'s causal past.
- `Conflicted`, `FlagsOK`: a landing records `Flag.stale` and `Flag.conflicted` (a list, since a change can be both), so staleness and conflicts are *data* in the log (G4 "never silent").
- T11, the op log: `LRepo`/`LStep` log every op with `main` after it. Undo is jj's `op restore`: `restore k` sets `main` to log entry `k`'s value, is gated like a landing, and is itself logged, so it can be undone. `undo_restores` (right after any op, undo gives back the previous `main` and content), `LRun.prefix` (the log and the store only grow), `Step.logged`/`LStep.repo_step` (logged steps are Level B steps or gated restores).
- M1 implementation (`Impl/Landing.lean`, done): an executable engine generic in a content `Backend` and an `ExecGate`, with a past cache that decides `Stale`, per-entry content snapshots (O(1) restore) and CAS by version. `land_refines` etc. (every operation is an `LStep`, flags satisfy `FlagsOK`), `land_complete`/`restore_complete`, `exec_proofGate`. Evidence `tools/land_check.py`.
- G2 (`Impl/LandingIndexed.lean`, done): the same engine over `Std.TreeMap`/`TreeSet` indexes, with every map operation counted in a `Cost` monad. Stale is decided by counting: per path, how often landed changes write it against how often the change's causal past does. A last-writer index is not enough, because of concurrent writers. Each landed change caches its causal past and write counts, and a merge absorbs its other parents by a depth-first walk that stops at the first parent's past. `land_sim` etc. (same results as the list engine, so `iexec_refines` gives `LRun`s), `land_cost` (at most `9·(1 + |deps| + |reads| + |writes| + merge)` map operations, where the merge term covers what the other parents bring that the first lacks, as in `Store.land_cost`), `land_cost_single` (at most one dependency: no history term). Evidence `tools/land_index_check.py`.

## Level B': facts and proof gates (P1-P3 proved)

- A fact extractor is any function of content (G7); D1 says it must factor through `content`.
- `LeanFacts.Decl`: name, statement hash, uses, axioms, and whether it is a theorem.
- `PinnedStable` (P1), `AxiomConserving` (P2), `NoSilentLoss` (P3), combined as `ProofGate`.
- `pinned_invariant`, `axiom_invariant`, `noSilentLoss_invariant`: along any run of the gated system, P1-P3 hold between the start and every later state; `proofGate_invariant_logged` includes restores (undo).
- The invariants assume `SubmitInvariant extract` (a submitted change not on `main` leaves the facts alone; every content-based extractor has it, `SubmitInvariant.ofContent`) and start from a state whose `main` names submitted changes. The earlier unconditional hypothesis made the extractor blind to the store, so for content extractors the invariants were trivial (`submitInvariant_unconditional_trivial`). `test_engine_proofGate` instantiates the whole chain for the test engine.
- P3 requires the surviving declaration to still be a theorem. Without that the gate is not transitive (theorem → sorry-free def → deleted, each step passing), and the P3 invariant is false.
- C17 (`spec/Mochi/Facts/`, `docs/proof-plan-c17.md`, done): the extractor, instantiated. Mochi imports Lean as a library and runs the elaborator in its own process, reading declarations, elaborated statement hashes, references, transitive dependencies, axioms (as `CollectAxioms` collects them) and `sorry` straight off `Lean.Environment` — not from `lean4export`. `extractB_mem` is the membership law `ExecGate.facts` asks for, so `factsGate`/`facts_proofGate` carry P1-P3 to the elaborated facts; `exprHash_inj` makes a statement hash mean the statement; `facts_twin` puts the facts on the store C9 already reads; `incrRaw_eq` makes re-extraction incremental, keyed on each declaration's interface. Command: `leanfacts`. Evidence: `factscheck` on `spec/` itself.
- **The gate on `mochi land`** (`Facts/Land.lean`, done): the facts are derived data in the store (`.mochi/facts`, `WS/.mochi/facts`, policy in `.mochi/pinned`), written by `leanfacts` and read by `mochi land`, so the gate runs in the proved core without `mochi` linking the elaborator. `verdict_ok_iff`/`flagged_iff` (flagged exactly when the gate fails), `mem_verdict_pinned`/`mem_verdict_axioms`/`mem_verdict_lost` (each list is exactly the spec's counterexamples), `verdict_is_spec_gate` (it is `Spec.gate` at the elaborated extractor). Landing never blocks: the verdict is a flag beside `stale` and `conflicted`, with a `gate` event and exit 3. `leanfacts gate` recomputes it exactly from the store (`verdictAt_is_spec_gate`).
- P5 at declaration granularity: `Agent/Decls.lean` with the text provider (atoms), `Facts/Decls.lean` with the elaborated one (names). `factStale_iff`, `declFlagsE_ok`.
- P6: obligations, as `sorry` facts with a queue (`Agent/Queue.lean`); over elaborated facts an obligation is a declaration whose proof really uses `sorryAx` (`Facts.obligations_sorry`).

## Level C: agents (next)

The agent-facing protocol, as a concurrent system over Level B:

- A workspace is a change under construction. Writes extend its edits, and every observed read extends its read set.
- `land` races between agents are interleavings of `Step`. The theorem is that every interleaving yields a run of B, so B's invariants hold under any concurrency.
- Footprints are advisory: `predictConflict w₁ w₂` is sound if, whenever it says no, landing both gives no conflict and no staleness between them.
- Resolver loop: a conflicted or stale landing produces an obligation, and a resolution is an ordinary change whose `dropped` set is recorded (T5).

## Level D: store (next, the big refinement)

The state is closer to the implementation:

- A content-addressed object map (`Hash → Obj`).
- A changeset WAL.
- A snapshot per landed change (tree of blob hashes, with conflicts as objects).
- Derived indexes.

Theorems:

1. **Refinement:** an abstraction function `abs : StoreState → Repo R`, and every store operation simulates a Level B step (or a stutter).
2. **Snapshot = render:** the stored snapshot at `main` equals `view landed`. For lines, this is that a graggle pushout of two snapshots equals the render of the union of their op sets.
3. **Cost C1:** a cost-instrumented semantics where every operation's store accesses are bounded by the change size times log n.
4. **Crash T10:** the Perennial-style crash relation (`ExtSemantics.crash`) over a Ferrite-style durable/volatile filesystem model, and crash adequacy, so recovery reaches `abs` of a prefix that contains every acknowledged write.
5. **Integrity T7:** caches that hold only values fetched by hash agree with the store.

## Levels E–G (back burner)

- **E:** the wire protocol as a labelled transition system. Frontends (CLI, FUSE, forge UI, mogit) are arbitrary clients, and the theorem is that A–D's invariants hold for every client behaviour.
- **F:** `mochid`, `mochi` and `mochi-fuse` written in a fork of L, refining D per function, using con-agua's method.
- **G:** `compile_correct` to Kraken x64 (exists), plus new backends for GDM AArch64 ELF and Mach-O with libSystem contracts.

## Ignore rules and git interop

- **Ignore rules are derived data of the tree (D1).** `.gitignore` files use git's exact pattern language and precedence: per-directory files, then `.mochi/info/exclude` (the counterpart of `.git/info/exclude`), then the user's global excludes file. Because they are ordinary versioned files, they merge like any other file. A Lean `ignored : Tree → Path → Bool` is the spec, differentially tested against `git check-ignore` on fuzzed patterns and paths.
- **Snapshot law:** a workspace snapshot contains exactly the tracked paths plus the untracked, non-ignored ones. As in git, a tracked file stays tracked when an ignore rule later matches it.
- **Ignore changes are flagged.** A change to `.gitignore` that would untrack or hide existing files is a *visible* effect in the forge, never silent.
- **`.gitattributes` chooses the file kind:**
  - `merge=`/`diff=` drivers map to kinds: `binary` and `-text` → Opaque, a registered kind name → that kind, the default → Lines.
  - `eol` and `text` normalisation is part of the Lines kind's `Doc` encoding.
  - `kindOf` therefore becomes a function of the tree. A change that alters a path's kind is a conflict with any concurrent edit of that path.
- **Other git features:** `.gitmodules` submodules are flattened into the monorepo at import; Git LFS pointers are resolved into blobs at import; `core.autocrlf`-style settings map to the eol attribute.

## Order of work

1. **A0 kinds:** a lines instance of `SeqType` with the `commute` law proved (the honest footprints for insert-after and delete), then `Opaque` and `Tree` with renames, then ignore rules and attributes. That covers arbitrary files.
2. **B:** flags in the log, undo, and the P2/P3 invariants (done).
3. **D, the snapshot = render refinement for lines.** This is the riskiest theorem and the one that validates the design, so do it before C.
4. **An executable reference implementation of D in Lean,** differentially tested against git, jj and pijul on replayed history from your repos. This is the first usable system.
5. **C:** agents and the forge on top of the reference implementation.
6. **D: cost and crash.**
7. **E–G.**
