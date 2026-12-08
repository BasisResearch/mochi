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
