# C17: Lean facts built into Mochi (m1-search)

Mochi is written in Lean, so it imports Lean as a library and runs the
elaborator **in its own process** on the repository it is storing. The facts
come off `Lean.Environment`, not from `lean4export`: declarations, elaborated
statement hashes, references, transitive dependencies, axioms (as
`CollectAxioms` collects them) and `sorry`.

Code in `spec/Mochi/Facts/` (proved core), `spec/Mochi/Shell/LeanFacts.lean`
(the trusted elaborator), `spec/LeanFacts.lean` (`leanfacts`, the command) and
`spec/FactsCheck.lean` (`factscheck`, the evidence driver).

## What a fact is

```
RawDecl := name, kind, stmt, value, refs, file, line, endLine
```

One constant as the elaborator left it. `stmt` is the hash of its elaborated
type and `value` the hash of its value — recorded for definitions, where
unfolding matters, and **not** for theorems and axioms, where the proof is
irrelevant. That is C14's `DeclFact` interface (`docs/proof-plan-c14.md`),
which P4-P6 were written against. `refs` is exactly the set of constants
Lean's `CollectAxioms` walks. A constant the elaborator generated has no
source range, so it is `written := false`: in the graph, which the closures
need, but not in the facts a gate reads.

A `Raw` report covers the whole environment, the toolchain's constants
included, so the closures below are defined.

### The statement hash means something

`Facts/Expr.lean` is how an elaborated `Expr` becomes bytes.

- `norm` is the statement up to irrelevant detail: `mdata` dropped, binder
  names erased, binder *info* kept (`{x : α} → p x` and `(x : α) → p x` are
  different statements to a caller).
- `eFlat` writes the expression as one token per node, `eParse` reads it back
  (`eParse_flat`), and `eFlat_inj` concludes that two expressions with the
  same tokens have the same `norm`.
- `exprBytes` is those tokens through `Impl/Codec.lean`, so it is injective
  (`Codec.enc_inj`), and `exprHash` is `objHash`, the proved SHA-256.
- **`exprHash_inj`**: equal statement hashes mean the same statement, unless
  SHA-256 collides. P1 (pinned statements) rests on this.

`eFlatA`/`constsAux` are the same functions with an accumulator, proved equal
(`eFlatA_eq`, `constsAux_eq`): Lean's terms are long left-nested application
spines, on which `++` is quadratic.

## The queries, each with its law

`Facts/Graph.lean`, proved in `Facts/Proof/Graph.lean`. `Keyed G` says no
name occurs twice, which is true of an environment.

| Query | Law |
| --- | --- |
| `Graph.uses n` | `mem_uses`: `Uses G n m`, i.e. `n` mentions `m` and `m` is a constant of the report |
| `Graph.deps n` | `mem_deps`: `Relation.TransGen (Uses G) n m` |
| `Graph.axiomsOf n` | `mem_axiomsOf`: `IsAx G a ∧ (a = n ∨ TransGen (Uses G) n a)` — `CollectAxioms`, as a membership law |
| `Graph.hasSorry n` | `hasSorry_iff`: `sorryAx` is among them |
| `Graph.defs q` | `mem_defs`: the declarations `q` refers to, by dotted suffix, as C9's `defs` does. Looked up through the last-component index (`mem_byLast`), which loses nothing (`lastComp_refers`) |
| `Graph.dependents n` | `mem_dependents`: what depends on `n`, the converse of `deps` |
| `Graph.sorries` | `mem_sorries`: the repository's unfinished proofs |
| `factsOf G` | `mem_factsOf`, `factsOf_axioms`, `factsOf_sorry` |

The dependency walk is C9's proved worklist closure (`Search.reach`,
`mem_reach`), so the work is the translation between declaration numbers and
names. The axiom closure runs reachability **backwards** from each axiom
(`axStep`, over `reverseAdj`), because a report has a handful of axioms and
hundreds of thousands of constants.

`uses_congr_refs`, `deps_congr_refs`, `axiomsOf_congr_refs`: the graph reads
`refs` by membership only, so deduplicating or reordering a declaration's
references changes no answer. That is what lets the shell drop the duplicates
Lean's library terms produce in their tens of thousands.

## The extractor, and its membership law

`Facts/Extract.lean`. `Spec/Facts.lean` states gates P1-P3 over an abstract
`extract : Repo R → Facts`; C17 instantiates it.

- An `Oracle` is what the elaborator reports for a set of source files: a
  **pure function** of their bytes. Every theorem holds for any oracle, so
  nothing rests on how Lean elaborates; the shell is trusted to compute one
  (`docs/TCB.md`).
- A `Src R` reads a repository's Lean files off its Level A content, and
  `leanExtract S E r = factsOf (E (S.files r.content))`.
- `leanExtract_submitInvariant`: D1, by `SubmitInvariant.ofContent`.
  `submitInvariant_ofLanded` is the same for any extractor that reads only
  the landed changes.
- **`extractB_mem`, the membership law.** Whenever the backend's state holds a
  repository's content, the executable extractor reports exactly the spec
  extractor's facts. This is the hypothesis `ExecGate.facts` and
  `Forge/Engine.lean`'s fact queries ask for, so instantiating it carries all
  of their theorems to the elaborated facts: `factsGate`, `facts_proofGate`,
  `facts_pinned`, `facts_axioms`, `facts_noLoss`, `facts_gate_logged`.

## Keyed for landing and search

`Facts/Repo.lean` puts the facts on the store C9 already reads.

- `leanSrc` is the Lean files of a `Search.Source`, each as one byte string.
- `factsOfState`/`factsAtChange` are the facts at the head and at a landed
  change; `facts_eq_f_log` says they are a function of the log (G7), so any
  agent can recompute and check them.
- **`facts_twin`**: on twin repositories the facts the fast binary computes
  are the facts of the state the log replays to, at the head and at every
  landed change. It is a corollary of C9's `fastSource_twin`.
- `obligationsOf`/`mem_obligationsOf`/`obligations_sorry`: C14's P6
  obligations over elaborated facts, so an obligation is a declaration whose
  proof really uses `sorryAx` — not one whose text mentions the word.
- `gateFor`/`gateFor_ok_iff`: the P1-P3 report for landing a change, through
  the proved `Forge.gateReport`.

## Incremental, keyed per declaration

`Facts/Incr.lean`. The **key** is per declaration and the **unit of
re-elaboration is the module**, which is Lean's own granularity: a module's
cache entry keeps its source, the declarations it reported, and the
`iface d = (d.stmt, d.value)` of every constant those declarations refer to.
A theorem's proof is not part of its interface, so landing a proof
re-elaborates the one module it is in and nothing downstream — the common
case, and the point of the exercise. A definition's value is part of its
interface, so changing one re-elaborates the modules that mention it and
stops there: a module that only mentions a *theorem* about it sees no
interface change (`factscheck incr` checks exactly this on a three-module
repository).

Facts, as opposed to elaboration, are per declaration without qualification:
`deps_congr_refs` and `axiomsOf_congr_refs` say a declaration's dependencies
and axioms are determined by the part of the graph it reaches, so only
declarations that changed and the declarations that depend on them can have
different facts. Layering Lean's command-level incrementality underneath, so
that a changed module re-elaborates only the commands after the first edit,
is the obvious next step and needs no change to any of this.

- `ModCache.fresh`: the source is unchanged and every recorded interface is
  the one the report gives now. `freshIx`/`depsOfDeclsIx` are the index forms
  the shell runs, proved equal (`ModCache.freshIx_eq`, `depsOfDeclsIx_eq`,
  `ifaceIx_get`).
- `incrFrom`/`incrRaw`: one pass over the modules in the checked order,
  reusing, for each module, the first cache entry that is fresh for it. The
  cache may hold several versions of one file (main's and each workspace's),
  so a landing elaborates a changed module once, not once per side.
- `ixAppend`/`ixAppend_get`: the index extended by a module's declarations
  answers as `ifaceIx` of the longer report, and `freshIx_of`/
  `depsOfDeclsIx_of` carry the core's rule to any index that does. So the
  shell builds the index over the imported base once per pass, not once per
  module.
- **`incrRaw_eq`, `incrFrom_eq`: the incremental report is the full report.**
  Two hypotheses: the cache is `Honest` (its entries came from real
  elaborations — `incrRaw_honest` shows every cache a pass produces is), and
  the elaborator is `ElabLocal`: what it reports for a module is determined
  by the module's source and the interfaces its report refers to. `ElabLocal`
  is the property Lean's own incrementality rests on. It is a hypothesis of
  the theorem, not an axiom, and `docs/TCB.md` records that the shell is
  trusted to meet it.

`Facts/Modules.lean` reads the import lines (`public import`, `import all`
and the other module-system modifiers included) and *proposes* an elaboration
order; `ordered` checks it and `ordered_sound` is the check's soundness, as
`validPairs` checks `lcsPairs`. `externalImports` are the toolchain modules,
projected once because no edit of the repository changes them; `Init` is
always one of them.

## C14 P5 with the elaborated provider

`Facts/Decls.lean`. With the text provider a declaration is a set of line
atoms (`Agent/Decls.lean`); with the elaborator it is a *name*, so the
footprint registry (`Agent.fpReg`, unchanged) is keyed by declaration name
and the facts decide what changed:

- `declWrites before after`: the declarations whose `iface` differs. A
  theorem whose proof changed is not a write (`thm_proof_not_write`), which
  is the point of C14's interface. `declWritesIx` is the index form, proved
  equal (`declWritesIx_eq`).
- `declReads G ws`: the declarations written, and what they use
  (`mem_declReads`, `mem_declReads_uses`).
- `factStale_iff`: the footprint's `Stale` is exactly "a landed change the
  lander had not seen wrote a declaration it reads".
- `declFlagsE_ok`: the flags the indexed landing engine records for that
  footprint are `FlagsOK`, so `decl_stale` is recorded exactly then. The
  engine is unchanged; only the key is.

## Evidence

`factscheck` (`spec/FactsCheck.lean`), on Mochi's own `spec/` as the first
repository:

- `factscheck slice DIR FROM COUNT` elaborates a slice and writes its
  oleans; `factscheck read DIR` then reads the whole report in one import.
  A full extraction is a loop of slices and one read.
- `factscheck read DIR` also checks `Keyed`, the hypothesis of every
  membership law: that no name occurs twice in the report.
- `factscheck axioms DIR [N]` compares `Graph.axiomsOf` with Lean's own
  `Lean.collectAxioms`, declaration by declaration.
- `factscheck diff DIR` compares the elaborated facts with C9's text reader
  (`Search/Lean.lean`): declaration names, `sorry`, the `uses` edges and the
  `defs` lookup.
- `factscheck incr DIR FILE OLD NEW` edits a file, re-extracts
  incrementally, reports how many modules were re-elaborated and which
  declarations' facts changed, and checks the result against a full
  re-extraction — the differential form of `incrRaw_eq`.

## Rules followed

`docs/plan-m1.md` and `docs/proof-plan-lines.md`: brute force first,
statements before proofs, no `sorry`, no new `axiom`, no `native_decide`, and
only I/O in `docs/TCB.md`. `Mochi/Facts/Main.lean` prints the axioms of every
theorem C17 claims; they are `propext`, `Classical.choice` and `Quot.sound`
and nothing else.

"Brute force first" here is `factscheck` rather than a `tools/*.py` script,
because the oracle is Lean itself: the axiom closure is checked against
`Lean.collectAxioms` declaration by declaration, the declarations and
`sorry`s against C9's text reader, and the incremental report against a full
re-extraction. A Python model could not stand in for any of the three.

## The gate on `mochi land`

`Facts/Land.lean`, wired into `Agent/Cli.lean`'s `landWith`. `Spec/Facts.lean`
states the gate; `Forge/Facts.lean` reports its counterexamples; this is what
a landing needs to run it.

The facts are **derived data in the store** (G7, `facts_eq_f_log`):
`leanfacts` elaborates and writes them, `mochi land` reads them. So the gate
runs inside the proved core of `mochi land` without `mochi` linking the
elaborator — `mochi` is 7.1 MB with the gate, against 221 MB for `leanfacts`,
which matters because `mochid` runs one `mochi` per request under memory
caps.

| File | What it is |
| --- | --- |
| `.mochi/pinned` | the policy: `pin NAME` pins a statement (P1), `approve NAME` allows a declaration to change or lose its proof. Nothing pinned and nothing approved means the gate is off (`PolicyFile.on`) |
| `.mochi/facts` | the facts of `main`, and the change it ended at, written by `leanfacts write` |
| `WS/.mochi/facts` | the facts of a workspace, and its base, written by `leanfacts write WS` |

`mochi land` then reports a `Verdict`: the `GateReport` and **how much it is
worth**, because a landing's after-facts are the workspace's and `main`'s
content after the landing is the workspace's content only when the landing
merged nothing:

| `How` | when | the report |
| --- | --- | --- |
| `off` | the policy pins nothing | not run |
| `missing` | no facts file | not run |
| `stale-facts` | `.mochi/facts` is for a different `main` | not run |
| `other-base` | the workspace's facts are for a different base | not run |
| `merged` | the landing was stale or conflicted | computed, approximate |
| `exact` | the landing merged nothing and both files are current | the spec's gate at this landing |

Proved:

- `verdict_ok_iff`, `flagged_iff`: the report is empty exactly when
  `ProofGate` holds, so a landing is flagged exactly when the gate does not.
- `mem_verdict_pinned` (**P1**), `mem_verdict_axioms` (**P2**),
  `mem_verdict_lost` (**P3**): each list is exactly the spec's
  counterexamples, so the flag names the pinned statements that changed, the
  (declaration, axiom) pairs that are new and the theorems that were lost.
- `verdict_is_spec_gate`: when the facts files hold the facts of the two
  repositories the landing goes between, the report is empty iff
  `Spec.gate (leanExtract S E) pol r r'` — the gate of `Spec/Facts.lean` at
  the elaborated extractor, whose run invariants are `facts_pinned`,
  `facts_axioms`, `facts_noLoss` and `facts_gate_logged`.
- `not_flagged_of_off`, `not_flagged_of_not_ran`: a gate that is off or did
  not run flags nothing.
- `parseFactsFile_render`, `parseCache_render`: the facts file and the
  incremental cache round-trip through `Impl/Codec.lean`.
- `gateVerdictAt`, `verdictAt_is_spec_gate`: the exact verdict
  `leanfacts gate` computes from the store, where both views are available
  (`gateSources`), whatever the landing merged.

**Landing never blocks** (G5). The verdict is a flag beside `stale` and
`conflicted`: `mochi land` prints it, puts it in `--json` under `gate`,
appends a `gate` event and a `flag` event to `.mochi/events.jsonl`, and exits
3. The remote protocol carries the gate inputs too (`Remote/Wire.lean`,
version 2).

Checked end to end in `tools/agent_workflow_test.sh` (`C17 gate: ok`): P1 on a
weakened pinned statement, P2 and P3 on a proof replaced by `sorry`, a clean
change passing, an approval letting a pinned statement change, stale facts
reported rather than used, and the gate off without a policy. `leanfacts gate`
agrees with `mochi land` on the same landing.

## Measured on Mochi's own `spec/`

255 modules, elaborated in process in slices of 20: **7 min 22 s**. The whole
report is then read off the oleans, one import per program: **16 programs in
4 min 5 s**.

**The repository is 16 Lean programs, not one.** `Main.lean` and `Mogi.lean`
both declare `main`, and neither imports the other, so Lean never has both in
one environment and the two constants are different things with the same
name. A merged report is not `Keyed`, and every membership law needs that.
So `readRaws` reports per program — the library (every module some other
module imports, with the toolchain), then each root module's own closure —
and **all 16 are `Keyed`**.

Getting that right took three corrections, each caught by the `Keyed` check
rather than by reading the code:

1. one merged report had 37 repeated names, the roots' own `main`, `walk`,
   `perform`, `readBytes`, `sysroot`, `gitText`, `lockStore` and their
   generated companions;
2. importing *library + root* for each root failed outright — `Mogi.lean` and
   `Mochi/Shell/Store.lean` both declare `lockStore`, and `Mogi` does not
   import it, so the import was a duplicate declaration;
3. reporting *library ++ the root's own constants* still mixed the two, so
   `Mogi.lean` and `FactsCheck.lean` came out not `Keyed`.

A root's report is its own closure, whole: the program Lean really
elaborates, which Lean itself keeps free of duplicate names.

The library program: **228734 constants, 7234 declarations written in
`spec/`, 3559 theorems, 0 unfinished, axioms exactly
`[Classical.choice, Quot.sound, propext]`.** That is the project's own claim
about itself, now computed by Mochi from the elaborator rather than read off
`#print axioms` lines.

### The axiom closure against Lean's

3000 declarations checked against `Lean.collectAxioms` (before the merge of
main): 50 differ, **all 50 with ours ⊇ Lean's, and none where ours misses an
axiom Lean found.**

Every difference is a declaration in an inductive ↔ constructor cycle, and
Lean's answer is the incomplete one. `Mochi.Crash.Step.eexist`'s type
mentions `Mochi.Crash.Step`, so its closure contains `Step`'s; Lean reports
`Step → [propext]` and `Step.eexist → []`, in a fresh state and in either
order. `CollectAxioms` inserts a sentinel `#[]` for the constant it is
visiting to break the cycle, and a constant whose walk was suspended by the
cycle keeps that incomplete entry. `mem_axiomsOf` specifies the true
transitive closure, which is also the safe direction for P2 and P3: the gate
can refuse a landing Lean would have let through, never the reverse.

### Against C9's text reader

On the library program's Lean files, measured before the merge of main
(6332 declarations then, 7234 now): 6332 elaborated declarations against the
text reader's 4975, 4641 of them shared.

- 319 **text only**: `main`, `hexStr`, `checkSha`, `Rng`, … — the executables'
  own declarations, which are in the other 13 programs' reports and not the
  library's.
- 1691 **elaborated only**: constructors (`Mochi.Tree.Reach.edge`), structure
  fields (`Mochi.Forge.GateReport.axioms`), `.mk`, derived instances
  (`instDecidableEqCall.decEq`) and `_private.*` names — real constants a text
  reader cannot name.
- `uses`: the text reader reports **24468 edges of which 20930 are real**, and
  the elaborator reports **38413 of which the text reader sees 20930**. So the
  syntactic relation has about 14% false edges and misses about 46% of the
  real ones — dot notation, instances, unfolded definitions.
- `defs` agrees with C9's on all 400 names sampled, and `sorry` disagrees
  nowhere (`spec/` has none).

### Incremental

On a 29-module slice of `spec/` (`Mochi/Lines`, `Tree`, `Spec`, `Store`):
full extraction 26.0 s; after touching `Mochi/Lines/Basic.lean`, which 28 of
the 29 transitively import, **1 module re-elaborated in 1.75 s** — 15× — and
the incremental report equals a full re-extraction.

On a four-module repository that isolates the rule:

| edit | modules re-elaborated |
| --- | --- |
| a theorem's proof (`:= rfl` → `:= by rfl`) | 1 of 3: the module it is in |
| a definition's value (`2` → `1 + 1`) | 3 of 4: every module whose report mentions it, and not `Side`, which imports the changed module's importer but never mentions the definition |

Each run checks the incremental report against a full re-extraction, which is
the differential form of `incrRaw_eq`.

## Landing speed (2026-12-09)

A W4 landing (arm C, `runtools.py land_w4c`) is `mochi refresh`, the facts of
main and of the workspace, then `mochi land`. Measured on the box on a copy
of the E2 dry run's store (`e1-dry-C-W4-k2-s00-r1`: PFR, 28 modules, 526
declarations, 429 016 constants with Mathlib), with a one-line edit to
`PFR/ForMathlib/Entropy/Basic.lean`, the largest module:

| step | before | after |
| --- | --- | --- |
| `mochi refresh` | 1.3 s | 1.3 s |
| imported base: import + project 428 217 constants | 42 s, twice | 0.6 s, once (base cache) |
| incremental pass bookkeeping (index rebuilt per module) | 7 s, twice | 0.05 s |
| elaborating the changed module | 4 s, twice (main's pass evicted the workspace's version and re-elaborated it) | 2.6-4 s, once |
| `factsOf` (graph over every constant) | 3-4 s, twice | 3.2 s for the workspace, main's on a task beside it |
| facts total (`leanfacts write` + `write WS` before, `write-all WS` after) | 112-117 s (131-148 s in the dry runs' logs) | **8.3 s**; 5.3 s when no module changed; 59 s the first time in an environment |
| `mochi land` (local store, gate on) | 1.2 s | 1.2 s |

Everything after is the same facts: on every run above, `.mochi/facts` and
`WS/.mochi/facts` are byte-identical to the deployed `leanfacts`', including
a weakened pinned statement (`entropy_nonneg` with an extra hypothesis),
which `mochi land` still flags (`how: exact`, `pinned_changed`), and two
workspaces with different versions of the same module landed alternately,
where the third and fourth rounds elaborate nothing.

Where the time went: the base projection hashed every statement of
Mathlib's 428 217 constants on every call, for an answer that only changes
when the toolchain or a package does. It is now kept beside the module cache
(`Shell/FactsBase.lean`, keyed by the executable, the imports and every
imported `.olean`'s path, size and modification time; `docs/TCB.md`).

Not taken, and why:

- **Statements from the agent's `.olean` files or from the build cache
  (C15a).** The agent writes both, so an `.olean` whose statement differs
  from its source would pass a weakened statement. The gate's guarantee is
  that its facts are the elaborator's facts of the source; it elaborates the
  source itself, and only the modules whose inputs changed.
- **Modules in parallel.** A one-lemma landing elaborates one module. When
  an interface change re-elaborates several, independent ones could run on
  tasks; `runFrontend` sets process-wide state (initializers, the search
  path), so that needs its own measurement first.
- **A smaller graph.** `factsOf` builds the graph over all 429 016 constants
  (3.2 s) to report the axioms of 526. Restricting it to what the
  repository's declarations reach would give the same lists, but that is a
  new theorem about `Graph.of`, not a shell change.

## Statement fingerprints, from `.olean` files (2026-12-09)

The lead's target (Kiran approved): a pinned statement's check compares
fingerprints of what it *means*, read from the `.olean` files a Lake build
already wrote, with no elaboration; a proof-only landing costs milliseconds;
`leanfacts write-all` stays the fallback.

**What a statement means** (`Facts/Fingerprint.lean`). Every constant is a
node (`FNode`, read by `nodeOf` off a `ConstantInfo`): kind, universe
parameters, the hash of its elaborated type (`stmtOf`, so `exprHash_inj`
applies), the hash of its body when Lean may unfold it (definitions, opaque
constants; abbreviations, instances and structure projections are
definitions), and what it mentions (the type's constants, the body's too for
a definition, an inductive type's constructors). A theorem's node has its type
and nothing of its proof. A statement means its node and every node it
reaches.

**The check.** Nodes before (`E`, main) and after (`E'`, the workspace).
`Flag E E' p`: some node `p` reaches in `E` differs between them.

| Law | What it says |
| --- | --- |
| `unflagged_same` | an unflagged `p` reaches exactly the same constants before and after, each the same node: nothing its meaning is made of changed |
| `fp_eq_of_unflagged` | so any fingerprint of those nodes (`closureNodes`) is unchanged; contrapositively, a statement whose meaning could change is one whose fingerprint inputs changed |
| `flag_symm` | walking before or after gives the same flag |
| `mem_changedSet` | the executable's changed set is exactly the changed names |
| `flagged_complete` | every pinned name that is flagged is reported, whether or not the fixpoint closed |
| `flagged_exact` | when the fixpoint closed (it reports so), only those |

The executable grows the changed set backwards along "mentions" until it is
closed (checked, not assumed) and reports the pinned names in it; out of fuel
it reports every pinned name. So the check never misses a change, and a
proof-only landing changes no node and flags nothing. All six use only
`propext`, `Classical.choice` and `Quot.sound`.

**The shell** (`Shell/Olean.lean`, trusted). Reads each repository module's
constants with `readModuleDataParts` (under the module system the full
constants are in `.olean.private`, saved together with the public `.olean`
and `.olean.server` and readable only with them; the public `.olean` shows a
theorem as an axiom). Imported constants (Mathlib, the toolchain) get no node
on either side, so the check is relative to the environment, and the shell
requires the same one before and after: `FactsBase`'s key of the imports'
whole `.olean` closure. A workspace's build must be fresh by Lake's own
verdict (`lake build --no-build`). `nodes-main BUILT` writes main's nodes from
a build of main's files; `promote WS` makes a workspace's nodes main's after
a landing that merged nothing.

**Evidence.**

- `tools/fingerprint_test.sh` (a Lake project): no change and a proof-only
  change flag nothing; **a definition made weaker with the statement's text
  unchanged** (`IsGood n := 0 < n` to `True`) flags exactly the statement
  using it, while the elaborated type-hash gate passes the same landing
  (`ok: true`, measured on the box); a weaker statement is flagged; an
  approved one is not reported; a stale build or none exits 4.
- `factscheck olean DIR`: the olean nodes against the elaborator. On PFR's
  W4 workspace (28 modules), **526 of 526 declarations agree** on statement
  hash, body hash, kind and a definition's mentions. (One process elaborating
  all 28 modules peaked at 77 GB: not for a box running evals.)
- PFR, W4 workspace, against main's nodes: a proof-only edit
  (`entropy_nonneg`'s proof) is clean; the weakened statement
  (`entropy_nonneg` with an extra hypothesis) flags exactly
  `ProbabilityTheory.entropy_nonneg`, as the elaborated gate does.

**Measured on PFR** (box, 526 pinned declarations, 799 repository constants):

| step | time |
| --- | --- |
| the check (`Fp.flagged`) | **4-5 ms** |
| reading the 28 modules' `.olean` files into nodes | 245 ms |
| the environment key (stat of every imported `.olean`) | 118 ms |
| Lake's freshness verdict (`lake build --no-build`) | 0.85-0.95 s |
| total `leanfacts statements` | 1.2-1.3 s |
| before: `leanfacts write` + `write WS` | 112-148 s |

**In `mochi land` (2026-12-09).** With the policy on and `MOCHI_LEANFACTS`
set, `mochi land` runs `leanfacts statements WS [BUILT]` and, when it exits 4
(it cannot say), `leanfacts write-all WS`. `statements` writes the
workspace's facts, from the same `.olean` files and the cached projection of
the imports (`repoRaw`, no elaboration), followed by the flagged names. The
core reads the two (`parseWsFacts`; the trailer travels inside the facts
bytes, so the remote protocol is unchanged) and adds the names to P1:

| Law | What it says |
| --- | --- |
| `parseWsFacts_render`, `parseWsFacts_plain` | the facts with a verdict after them read back as both; without one, as before |
| `mem_withFp_pinned` | a reported changed statement is one the facts report or one the fingerprint file for this landing (its base, a verdict that ran) names; every such name is reported |
| `withFp_rest` | P2, P3 and how the verdict was reached are unchanged |
| `withFp_flagged` | a landing the facts flag stays flagged: the fingerprints never weaken the gate |

Main's nodes are labelled with the change and a digest of main's Lean files,
so a landing that touches no Lean file (a claim, the board) leaves them
current. `nodes-main` and `promote` keep main's nodes and facts together.

**E2.** The harness builds the workspace in its own directory and passes it
as BUILT; the agent's `.olean` files are never read (PREREG amendment
2026-12-09). Measured on the box, PFR W4 task, one-lemma landings:

| step | before (deployed `leanfacts`) | change 113 (`write-all`) | now |
| --- | --- | --- | --- |
| harness build of the workspace | none | none | 5.0 s (`lake build`, 1 module) |
| P1, the pinned statements | (in the next row) | (in the next row) | **4 ms** check; 1.3 s with Lake's freshness verdict and reading the `.olean` files |
| P1-P3 facts | 109 s (`write` 55 s + `write WS` 54 s) | 5.3-8.3 s | 5.6 s in all (facts 2.9 s, imports' projection 1.0 s) |
| `mochi land`, total | 110 s | 7-10 s | 6.3-6.5 s |
| main's nodes after the landing | none | none | 0.18 s (`promote`), or 10.7 s (rebuild after a merged landing) |

In the harness self-test (`w4/selftest.sh`, arm C) every landing used the
fingerprints, the weakened statement and the lost proofs were flagged, and
the grade was the reference one. `factscheck olean` on PFR: facts from the
`.olean` files equal the elaborator's (526 declarations, 0 differ).

**Not done yet.** P2/P3 still take about 4 s (`factsOf` over the imports'
428k constants). A per-environment table of the imported constants' axioms
would make them milliseconds too, with a proof that it equals
`Graph.axiomsOf`.

## What is not done

- **Inside a module.** The unit of re-elaboration is the module. Lean's
  command-level incrementality (`runFrontend`'s `--incr-load`) would cut a
  changed module down to the commands after the first edit; nothing above
  needs to change for it.
- **Memory: where it goes, and what can be done.** All figures below are
  `RssAnon` from `/proc/self/status`. The earlier C17 figures used RSS, which
  conflates anonymous with file-backed pages, and that is why the first
  diagnosis was wrong.

  **The leak is `importModules` reading compacted regions into anonymous
  memory and never returning it when the environment is dropped.** Measured
  on `Mochi.Impl.Fast.Store`'s closure, importing it repeatedly in one
  process:

  | | per import | after 6 imports |
  | --- | --- | --- |
  | `loadExts := true`, initializers on | +570 MB | 3423 MB |
  | `loadExts := false`, initializers off | +570 MB | 3423 MB |
  | with `Environment.freeRegions` | 0 | **562 MB, flat** |

  So it is not the extension state, not the initializers, and not Lean's
  builtins: it is the region read, and `freeRegions` reclaims *all* of it.
  There is no second leak — that accounts for the whole 60 GB.

  **`freeRegions` cannot be used on the elaboration path.** After
  `runFrontend` it reclaims nothing (545 → 545 MB) and segfaults a few
  modules later: the elaborated environment is not the handle that owns the
  regions, and something still points into them. `Elab.async := false` stops
  the crash but still reclaims nothing, and the cost stays ~425 MB per module
  (8.5 GB after 20). `ImportArtifacts`, which `runFrontend` accepts, is only
  a set of file paths, so it cannot hand over already-loaded regions either.

  **Not re-importing works, but Lean forbids it.** Importing the toolchain
  once and running each module's commands on top of one accumulating
  environment (`rawShared`: `Parser.parseHeader` to skip the module's own
  `import` lines, then `Elab.IO.processCommands`) costs **3.5 MB per module
  instead of 570** — 3191 MB at 140 modules of `spec/`, against about 60 GB
  the other way. But 35 of those 140 modules fail, and the dominant cause is
  a **`PANIC` in Lean's `AsyncConsts.add`: "duplicate normalized declaration
  name"**, because Lean normalises away the `_private.<Module>.0.` prefix and
  two modules that each generate a `match_1.eq_1` for the same function then
  collide. Skipping the header also loses `import all`'s access to another
  module's private names. Lean assumes one module per environment, and that
  cannot be worked around from outside it.

  **So the bound is explicit instead of guessed.** `elabUntil` elaborates
  modules while `rssAnonMB` stays under a budget and reports where to resume;
  `factscheck budget DIR FROM MB` drives one pass and a loop that runs until
  the index reaches the end always makes progress. Measured on `spec/` with
  an 8000 MB budget: **266 modules in 18 processes, 7 min 48 s, peak 9619 MB,
  266 oleans**, with slices of 2 to 20 modules — sized by what the modules
  actually cost rather than by a fixed count, so the heavy proof files get
  short slices automatically. Peak runs about one module over the budget,
  because the check is between modules and a module costs its import plus its
  own elaboration; set the budget that much below the real limit.

  `rawShared` stays as the measurement that shows what Lean would have to
  change for one process to be enough — a way to share loaded regions
  between imports, or to free them safely — and `factscheck shared` is how a
  repository finds out whether it trips the invariant.
  `tools/lean/import_leak.lean` is the minimal reproduction: 573 MB per
  import unbounded, flat with `freeRegions`.

- **A repository's `#eval`s run.** Elaborating a file runs it, so a full
  extraction of `spec/` pays for `Mochi/Search/Check.lean`'s 300-case
  brute-force check. The incremental path pays it only when that file changes.
- **`leanfacts` warns rather than splits.** It builds one graph over the
  store's Lean files and reports when the result is not `Keyed`, instead of
  answering about an arbitrary one of two same-named constants. Per-program
  queries are the obvious next step (`readRaws` already does the split).
- **`leanfacts` is its own executable**, not a `mochi` subcommand, so that
  `mochi log` does not link Lean's elaborator. The facts it computes are the
  facts of the Mochi store's content, through the same loader and source
  reader `mochi search` uses (`facts_twin`).
- **`mochi land` does not gate on elaborated facts yet.** `factsGate` and
  `facts_proofGate` instantiate the gate for the snapshot backend; wiring it
  into the fast store the CLI uses needs the same texts bridge C9's
  `fastSource_twin` provides, which is C16/C18 work.
