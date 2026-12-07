# Forge API for agents (C8)

Plan item 4 of `docs/plan-m1.md`: the forge is an API first, and the UI is
one client of it. Every query is a pure Lean function over the proved core
with a theorem against the spec. There is no unverified logic between the
store and the answer: `mochi forge` is one read-only process of the store
protocol, and its shell function only parses the query and prints
(`docs/TCB.md`).

## Layers

| Module | Over | Queries |
| --- | --- | --- |
| `Forge/Facts.lean` | a fact set (`LeanFacts.Facts`) | `obligations` (P6), `factsOf`, `proved`, `gateReport` |
| `Forge/Engine.lean` | the landing engine (`Impl/Landing.lean`, C1) | `changes`, `landings`, `staleLandings`, `conflictedLandings`, `conflicts`, `preview`, `pending`, `obligationsNow`, `gateReportFor` |
| `Forge/Repo.lean` | a `mochi` repository (the snapshot store, C2/C3) | `changes`, `doc`, `conflicts`, `blame`, `files` |
| `Forge/Json.lean` | JSON values | `J.enc`, `parse` (`parse_enc`) |
| `Forge/Wire.lean` | forge answers | `Answer`, `encode`, `decode` (`decode_encode`) |
| `Forge/Api.lean` | the fast store the `mochi` binary writes | `Query`, `answer`, `serve` (`forge_readonly`, `serve_decode`) |

## What each answer is (theorem names)

- **Changes** (`Repo.mem_changes`, `Engine.mem_changes`): exactly the
  submitted changes, each with dependencies, read/write sets, provenance
  (`Meta`: agent and intent) and whether it is on `main`.
- **Stale and conflict flags** (`Engine.recorded_flags`): every flag list the
  engine's op log records was Level B's `FlagsOK` at the moment it was
  recorded, against the store as it was then and the `main` just before.
  `staleLandings_sound`/`conflictedLandings_sound` turn that into `Stale` and
  `Conflicted` facts per landing.
- **Landing previews** (`preview_ready`, `preview_blocked`,
  `preview_complete`, `preview_land`): for a pending change, the exact flags
  a landing now would record and whether the gate allows it; a ready, allowed
  preview lands and records exactly those flags.
- **Conflicts on main** (`Engine.mem_conflicts`, `Repo.mem_conflicts`): the
  paths (files) whose Level A view is not clean.
- **Per-hunk provenance** (`Repo.blame_isSome`, `blame_sound`,
  `blame_unique`): defined exactly when the file is clean; the hunks
  concatenate to the document the view denotes, adjacent hunks name different
  changes, every line of a hunk was inserted by that landed change, whose
  agent and intent the hunk carries, and no other submitted change inserted
  it.
- **Obligations and proof facts** (`mem_obligations`, `mem_obligationsNow`,
  `mem_factsOf`, `mem_proved`): the `sorryAx` declarations on `main` and each
  declaration's facts, from any executable extractor that agrees with the spec
  extractor up to membership (the hypothesis `ExecGate.facts` already uses).
- **Gate reports** (`gateReport_ok_iff`, `gateReportFor_ok`,
  `gateReportFor_mem`): the three lists are exactly the counterexamples to
  P1 (pinned statements changed), P2 (new non-standard axioms) and P3
  (theorems lost); the report is empty iff the gate allows the landing.
- **End to end** (`Api.serve_twin`, `Api.serve_decode`): on every repository
  the fast `mochi` produces, `mochi forge` prints the encoding of these
  answers over a store that reads faithfully (`faithful_ofF`) as the `Good`
  reference store, and decoding the printed JSON gives back exactly that
  answer.
- **Read-only** (`Api.forge_readonly`): routed through `runProc`, the
  command's batch is empty, so it never begins a write. Like every command it
  boots the store protocol first, which recovers a torn store if the
  protocol says so.
- **Wire format** (`Json.parse_enc`, `Wire.decode_encode`): the JSON is
  standard (RFC 8259; strings escape `"`, `\` and control characters),
  printed without whitespace, and `decode (encode a) = some a`: the encoding
  loses nothing and adds nothing.

## The `mochi forge` command

```
mochi forge changes | files | conflicts | blame PATH
```

Run in a directory holding `.mochi`. Each prints one JSON object (shapes in
the header of `Forge/Wire.lean`), e.g.

```
$ mochi forge blame src/app.py
{"path":"src/app.py","inode":6,"hunks":[
  {"change":1,"agent":"alice","intent":"scaffold the app","lines":[{"id":7,"text":"def main():"}]},
  {"change":2,"agent":"bob","intent":"add greeting","lines":[{"id":12,"text":"    greet()"}]}, ...]}
```

`hunks` is `null` when the file is conflicted; paths are arrays of
components.

## The viewer (an untrusted client)

`viewer/forge.html` is a static page that renders forge answers: files with
their status, per-hunk blame with each change's agent and intent, the change
list, and conflicts. It computes nothing the forge answers, inserts all text
with `textContent`, and loads no external resources.
`tools/forge_view.py [REPO] [OUT.html]` runs `mochi forge` for every query
and live file and writes a self-contained copy of the page with the answers
embedded. The page can also open a saved bundle. `#file=PATH` and
`#view=changes|conflicts` select a view.

## Evidence

- `tools/forge_check.py`: random repositories built with `mochi` (snapshots,
  concurrent `--on` branches, merges, conflicts, tree conflicts); every
  `mochi forge` answer must parse as standard JSON, leave `.mochi`
  byte-for-byte unchanged, and agree with an independent model (lines are
  unique tokens, so each line's author is known without a diff) and with
  `mochi show`.
- `#guard`s in `Forge/Json.lean` and `Forge/Wire.lean`: round trips of
  sample values and answers (escapes, nesting, all numbers below 2000, all
  characters below 200).
- `spec/Mochi/Forge/Tests.lean`: every engine state reachable in up to six
  operations over a small alphabet; `preview` agrees with `land`, `landings`
  with the log, `conflicts` with a brute-force computation, gate reports with
  the gate.

## Gaps (for the lead)

- **The `mochi` CLI does not run the landing engine.** `mochi merge` lands
  through the snapshot store with no read sets, flags or gates, so the
  engine queries (flags, previews, gate reports) have no on-disk repository
  to serve yet; they are a library API over `Impl.State B`, run in
  `Forge/Tests.lean` on the test register backend. There is also no
  executable landing `Backend` for the repository registry (its `Clean` is
  not decided outside the `Good` invariant). Connecting the two is the
  natural next task, after which `mochi forge` gains `landings`, `pending`
  and `gate` queries with the theorems already proved here (and `Answer`
  constructors with their round-trip cases).
- **No fact extractor yet.** The facts queries take an extractor as a
  parameter (with the membership law); the Lean extractor (lean4export +
  con-agua, design §2b) does not exist, so `mochi forge` has no `obligations`
  query on real Lean files yet.
- **Cost.** `mochi forge` loads with the fast loader but expands every change
  (`expandChange`) and finds each line's owner by scanning the landed
  changes: brute force first. An owner index (line id ↦ change, derived data
  with `index = f(log)`, as C9 plans) is the obvious optimisation.
- **Conflict structure.** A conflicted file answers `conflicted: true`; the
  alternatives inside the conflict are not yet a query.
- **The decoder is strict.** `Json.parse` accepts exactly what the encoder
  prints (no whitespace, naturals only). That is all the round trip needs;
  clients use any JSON parser.
- **The viewer is a snapshot.** It reads answers written by
  `tools/forge_view.py`; there is no server. A live view needs `mochid`
  (design §6), which would serve the same `Answer`s.

## Fast path and `forge bundle` (2026-12-06)

`mochi forge bundle` answers changes, files, conflicts and every live file's blame in one load. Its JSON is the four single answers' objects, with the blames as a list of `{"path","inode","hunks"}`; `Wire.decode_encode` covers it.

`Forge/Fast.lean` serves every query fast. The query reads the same source, gets the same answers and prints the same bytes.
- **Linear expansion.** The source comes from `srcOfF`, whose expansion of compact changes is linear. `srcOfF_eq` proves it equals `Src.ofF`.
- **Owner index.** Blame looks lines up in an owner index, (key, line id) ↦ first landed inserter. It is derived data, a function of the store and `main`. `ownerIx_get` proves a lookup equals `Repo.owner`, and so `answerIx_eq` proves the answers equal `Api.answer`.
- **Checkpoint.** The store loads through the checkpoint path. `serveC_eq` proves that on files `mochi` produced this prints exactly `Api.serve`.

On the dogfood store (Mochi's own repository, one change of about 75,000 edits), each query took about 100 s on the MBP. They now take about 2 s, and `bundle` with all 303 blames takes 2.5 s.
