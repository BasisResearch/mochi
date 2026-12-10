# Proof plan C15b: build-graph read sets

Board task C15b (owner c15-graph). design.md §3 says a change's read set holds
"files opened, symbols resolved, build-graph inputs". C13 captures the files
opened and C14 P5 the declarations used. This task adds the build-graph inputs:
a change built its Lean files against the modules they import, so it read
those modules even if it never opened them.

## What `land` does

1. **The graph is Lake's.** `tools/lake_imports.py WS` asks Lake for every
   module's direct imports (`lake query +M:imports --json`) and writes
   `WS/.mochi/imports`. Each line is a module's file followed by its imports'
   files, tab-separated and workspace-relative. Lake's facet lists only the
   workspace's own modules, so every module also imports its package's
   `lake-manifest.json` and `lean-toolchain`, which pin everything from outside.
   On Mochi's `spec/` it takes about 3 s and finds 267 modules and 1,099 edges.
2. **The roots** (`builtRoots`) are the Lean files the workspace writes: new
   files, or files that differ from the base view.
3. **The read set** gets `importClosure g roots`: the roots and every file
   reachable from them by import edges, minus what is already read
   (`graphReads`). This uses C9's proved worklist `Search.reach` over numbered
   nodes. The files go into `rd` before the snapshot, so they are recorded in
   the change's read set (`readKeys`). The engine then flags the change stale
   the usual way, at file level, with no new engine.
4. **The report** lists them under `build_reads` (JSON). The text output says
   how many there are. Without a graph file nothing changes.

The wire protocol goes to version 3 (`Input.imports`). The client and `mochid`
must be upgraded together. A version-2 client gets the usual "upgrade" refusal.

## Statements (`spec/Mochi/Impl/Agent/BuildGraph.lean`)

- `mem_importClosure`: `q ∈ importClosure g roots ↔ ∃ r ∈ roots, Star (Imports g) r q`.
- `graph_flagged` checks against the change's own graph. It assumes the
  following:
  - the change's reads are `readKeys tops names`, which `snapshot` records
    (`fsnapshot_eq`);
  - `names` covers the closure (`graphReads_cover`);
  - an unseen landed change wrote the base file at a path the roots reach.

  Then `Flag.stale ∈ r.flags` for `landReport`. The proof goes through
  `landReport_flags` (`FlagsOK`).
- `graph_cover`, the key lemma, is pure relations. Let `IC` be the change's
  graph, `IM` main's graph and `U` the changed files. Suppose every file not in
  `U` imports on main only what it imports in the change's graph. Then every
  `IM`-path from `r` to a file in `U` has some file in `U` that is
  `IC`-reachable from `r`. Take the first changed file on the path: every file
  before it is unchanged, so its edges are the change's own.
- `land_graph_sound`: **no missed staleness for imported modules, against
  main's graph.** Suppose a module is reachable on main, after the landing,
  from a file the change built, and an unseen landing changed it. Then
  `mochi land` reports `stale`. The hypothesis `hagree` is Lake's: a module's
  imports are read from its own file.

## Brute force first

`tools/graph_reads_check.py` checks (A), that the closure is `Star`
reachability, and (B), `graph_cover` with the read set as `land` computes it.
It runs random graphs with cycles and duplicate entries, change edits, unseen
edits, and overlapping edits merged either way. Over 4 seeds × 20,000 trials it
found 0 closure mismatches and 0 misses in about 52,000 cases where a changed
file was reachable. Two mutants must fail:

- **m1** reads only the strict closure, without the roots. It missed 2,708 of
  13,035 cases. Another landing can add an import to a file the change also
  edits, and the text still merges cleanly. So the change's own built files
  must be read too.
- **m2** lets a file nobody unseen wrote gain an import on main. It missed 458
  of 13,482 cases. This is why `hagree` is a hypothesis.

## Tests

- `tools/agent_workflow_test.sh` (section C15b) uses a three-module chain
  C → B → A. Changing only C, when A changed on main, is stale through the
  graph. A module that imports A without naming anything in it is not caught
  by C14's declaration reads or without the graph. A toolchain bump makes
  in-flight Lean changes stale.
- `tools/graph_reads_spec_test.sh` runs on Mochi's own `spec/` with Lake's real
  graph. One agent appends a line to `Mochi/Impl/Hash.lean`. Another changes
  only `Main.lean`, which imports Hash only transitively. The second landing is
  stale on `spec/Mochi/Impl/Hash.lean` with `decl_stale: []`: only the graph
  sees it. Its build-graph read set has 168 files. The same change without the
  graph is clean.

## Limits

- The graph is sent by the client and trusted (`docs/TCB.md`). A missing or
  wrong graph weakens the read set but never changes what lands.
- Roots are the files the change writes, not every file Lake rebuilt. A change
  that only reads a Lean file is covered by its captured reads, as before.
- The read set is file-level. A comment-only change to an imported module
  flags dependents. C14's declaration reads are the finer signal. C15b is the
  sound coarse one that catches what names cannot, such as instances, notation,
  simp sets, macros and options.

## The graph without a tool run (multilean, 2026-12-10)

Nobody ran `tools/lake_imports.py`, and agents on other Lake projects (Cove) do not have it,
so build-graph reads were off in practice. `mochi land` and `resolve` now read the graph
from the files they already walk when the workspace has no `.mochi/imports`
(`Agent/HeaderGraph.lean`, client side, so remote landings send it as before). A file there
still wins; one with no edges (`off`) leaves only the change's own files as build reads.

* The header reading is the build cache's `importsOf` (every token after `import`, so
  `public import`, `meta import` and `import all` are covered); packages are directories
  with a `lakefile.lean` or `lakefile.toml`, a file belongs to the innermost one, and its
  module is its path below it (Lake's default layout, as `lake_imports.py` assumed).
  A module imports every workspace file of a module it names (any package) and its
  package's `lake-manifest.json` and `lean-toolchain`.
* `headerGraph_cover` (standard axioms): every module the header names is an edge, so
  `land_graph_sound` applies whenever the header reading over-approximates Lake's graph.
* Differential against Lake (`tools/header_graph_check.sh`) on Mochi's `spec/`: Lake 1,653
  edges, headers 1,653, none missing, none extra; 1.7 s for 382 modules.
  (`lake_imports.py` itself now fails on the whole checkout: Lake does not know the vendored
  `vendor/lean-zip-common`'s modules.)
* Tests: `agent_workflow_test.sh` (a package with a lakefile and no `.mochi/imports` is
  stale through the graph; `off` turns it off), `graph_reads_spec_test.sh` (on `spec/`, the
  header graph gives the same 246-file read set as Lake's and the same stale flag).

Effect on the fleet: every Lean landing now reads what its edited files import, so a change
whose imports changed on main since its base is `stale` (refresh, rebuild, resolve), as
the build itself needs. Decision C15b-D1 on the board (default: on).

## Why it is stale: the import chain (C15b-D1, accepted (A), 2026-12-10)

A landing stale on a file it never opened now says which imports led there. Text:

    stale through imports: spec/Main.lean → spec/Mochi/Impl/Fast/CkptB.lean → spec/Mochi/Impl/BCodec.lean → spec/Mochi/Impl/Log.lean → spec/Mochi/Impl/Hash.lean (the last changed on main since your base)

JSON: `stale_via: [{path, via}]`. For each stale path that is neither a file the change
writes nor one it read directly, `importChain` (`BuildGraph.lean`) searches breadth first
from the written files and reports a shortest chain, only after `chainB` checks it:
`importChain_sound` (standard axioms) says every reported chain starts at a written file,
each step is an import edge of the graph `land` used, and it ends at the stale file. It is
computed in `withFields` from the head's tree only (not the store, so mochid2's
`landExtra_thin` still holds by `rfl`). Tests: `agent_workflow_test.sh` (C → B → A, text and
JSON), `graph_reads_spec_test.sh` (the chain above on `spec/`).

Follow-up that cuts the extra stales: C25-E's per-declaration narrowing (a change is stale
on an imported module only when a declaration it uses there changed).
