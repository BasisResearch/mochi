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
| `Forge/Views.lean` | the same `Src` (C16, for the UI) | `entries` (a directory), `dirPaths`, `history`, `histories`, `changeAt`/`editsOf`, `searchPaths`/`searchLines`, `rawOf`/`raws` |
| `Forge/Json.lean` | JSON values | `J.enc`, `parse` (`parse_enc`) |
| `Forge/Wire.lean` | forge answers | `Answer`, `encode`, `decode` (`decode_encode`) |
| `Forge/Api.lean` | the fast store the `mochi` binary writes | `Query`, `answer`, `serve` (`forge_readonly`, `serve_decode`) |

## What each answer is (theorem names)

- **Changes** (`Repo.mem_changes`, `Engine.mem_changes`): exactly the
  submitted changes, each with dependencies, read/write sets, provenance
  (`Meta`: agent and intent) and whether it is on `main`.
- **`merge heads` changes are folded** (`Forge/Fold.lean`, `Repo.mem_changes`,
  `Repo.changes_past_iff`). One appears when a workspace lands on an old
  base while `main` has moved: the landed change depends on its base only,
  so `main` has two heads, and the next `workspace new --base head` or
  `refresh` first lands a change with no edits on both, by whichever agent
  comes next. It records no content and nothing anyone saw. The forge's
  `changes` omits it and lists each other change with its dependencies
  folded through it (a dependency on it becomes its dependencies,
  repeatedly). Between the changes listed, a path along folded dependencies
  exists exactly when one is in the other's past in the store, so stale
  flags, sides and provenance read the same history. The store and `mochi
  log` keep it, and `change N` still answers for it. It is not removed from
  the store: the only way to drop it would be for the landing to depend on
  the other head, which would say the landing saw that head when it did
  not.
- **Stale and conflict flags** (`Engine.recorded_flags`): every flag list the
  engine's op log records was Level B's `FlagsOK` at the moment it was
  recorded, against the store as it was then and the `main` just before.
  `staleLandings_sound`/`conflictedLandings_sound` turn that into `Stale` and
  `Conflicted` facts per landing.
- **Landing previews** (`preview_ready`, `preview_blocked`,
  `preview_complete`, `preview_land`): for a pending change, the exact flags
  a landing now would record and whether the gate allows it; a ready, allowed
  preview lands and records exactly those flags.
- **Conflicts on main** (`Engine.mem_conflicts`, `Repo.mem_conflicts`,
  `Repo.conflicts_nil`): the files of `main` whose Level A view is not clean.
  A file of `main` is an inode in its head tree. A conflicted inode that is no
  longer in the tree (removed, or re-created by a resolve, as `snapshot` does
  with any conflicted file) is not part of `main` and is not listed. While the
  tree itself is conflicted, every conflicted inode is listed. With a clean
  tree, `main` has no conflicts iff every file in its tree is clean.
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
- **A directory's entries** (`Views.mem_entries`, `entry_file`, `entry_dir`,
  `entry_complete`): the children of one directory, read off `files` (hence
  off the tree the Level A tree view denotes, `files_sound`), never guessed
  from a path string. A file entry carries that file's inode and whether its
  content is clean; a directory entry names a prefix of a longer live path;
  no live child is missing. `childAt_iff` is the one fact about path
  arithmetic involved. `dirPaths` enumerates every directory, so one bundle
  carries the whole tree.
- **History per file and per directory** (`Views.mem_history`,
  `history_sound`): exactly the landed changes that wrote a file at or under
  a path, in store order. A display path is turned into file *keys* through
  the tree (`fileKey` of the inodes under it), so a rename keeps its history.
  `histories` (`mem_histories`) answers every directory's and every live
  file's history in one load.
- **One change** (`Views.change_edits_sound`, `mem_insIds`, `mem_delIds`):
  the change's row plus, at each key it wrote, the ids it inserted and the
  ids it deleted. The inserted ids are exactly the lines that change inserted
  there, and `inserts_unique` says no other change in the store inserted
  them: a change page is as exclusive as blame.
- **Search** (`Views.searchLines_sound`, `searchLines_complete`,
  `mem_searchPaths`): the live paths containing the needle, and every line of
  a clean live file containing it, each attributed to the landed change that
  inserted it — and no other change in the store inserted that line. No
  matching line of a clean live file is missing. The match itself is
  `List.IsInfix` over the characters `lineText` decodes (`occurs_iff`); line
  text is display data, the attribution is proved.
- **A file's bytes** (`Views.raw_denotes`, `raw_conflicted`, `checkout_raw`):
  the file's lines' texts, one per line and in order, joined by newlines. The
  document is the one the Level A view denotes, and a conflicted file has no
  bytes. `checkout_raw` says every file `Impl.checkout` writes is this
  answer, so with `show_file` these are the bytes `mochi show PATH` prints.
  On the wire a byte is a number (`Api.bytes_roundtrip`). The line texts are
  the ones the store recorded, as for `lineText`.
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
mochi forge changes | files | conflicts | blame PATH | bundle
              | tree [DIR] | history PATH | histories | change N | search NEEDLE
              | raw PATH | raws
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
components. The C16 queries print, in the same style:

```
$ mochi forge tree src
{"dir":"src","entries":[{"name":"app.py","dir":false,"inode":11,"clean":true}]}
$ mochi forge change 2
{"change":2,"info":{"id":2,...},"edits":[{"key":["f","11"],"path":["src","app.py"],
  "tree":false,"ins":[{"id":15,"text":"    bye()"}],"del":[]}]}
$ mochi forge search greet
{"search":"greet","paths":[],"lines":[{"inode":11,"path":["src","app.py"],"line":13,
  "text":"    greet()","change":1}]}
```

`entries` is `null` when the tree itself is conflicted; `info` is `null` when
no change has that id. `raw` answers a file's bytes, one number per byte, and
`raws` answers every live file in one load:

```
$ mochi forge raw README.md
{"path":"README.md","raw":[35,32,68,101,109,111,10, ...]}
```

## The viewer (an untrusted client)

`viewer/forge.html` is one static page that renders forge answers in a
GitHub-style layout (docs/forge-ui-plan.md): a project home with the
directory listing, the latest landing per row and the README; a file view
with line numbers and a blame toggle; Markdown files opened rendered, as
GitHub does (headings with anchors, nested and task lists, tables, alerts,
fenced code coloured at build time, links and images resolved against the
file), with a Preview | Code toggle, and a line permalink opening the code; change pages with what the change
inserted and deleted; history per file and per directory; conflicts; search;
and a formalisation tab. Light is the default theme whatever the operating
system says (dark and follow-the-system are behind the toggle); the accents
are the trans flag's `#5BCEFA` and `#F5A9B8`, and the header mark is
`assets/mochi-logo-outline.svg`.

It derives no fact of its own. Presentation is Markdown layout, code
colouring, and the short form of a git-imported author line or commit sha
(hovering shows the string the forge answered); in a snapshot the search box
filters the answers the page holds. All text is inserted with `textContent`,
link targets are restricted to `http(s)` and in-page routes, and the only
things fetched are the site's own JSON files.

`tools/forge_site.py OUT NAME=REPO ...` writes the multi-project site: the
project list at `/` and each project at `/<project>/`. Per project it runs
three queries, `site` (`Forge/Site.lean`: everything the viewer shows,
including landings with their flags, what each change edited, declarations,
the obligation queue and progress), `histories` and `raws`, colours each
file's lines with Pygments, and writes

    <project>/index.html        the page, with a summary: counts, the newest
                                   changes in brief, the root listing, the README
    <project>/part/changes/<k>.json  the changes with ids from 100k, and their landings
    <project>/part/dir/<dir>/_dir.json  a directory's entries, histories and last changes
    <project>/part/{flags,paths,rest}.json  unclean landings; live paths; proofs and conflict sides
    <project>/reads/<id>.json      what a landing read
    <project>/blame/<path>.json    one file's blame, fetched when it is opened
    <project>/hl/<path>.json       its lines' colours, from a real lexer;
                                   for Markdown also its fenced blocks'
                                   colours, by the language each names
    <project>/outline/<path>.json  its declarations, with `sorry` marks
    <project>/change/<id>.json     what one change edited
    <project>/raw/<path>           the file itself, byte for byte (`raws`)
    <project>/bundle.json          the whole bundle: the Download bundle link,
                                   and the line index the search box fetches

so a page stays small however big the repository is: with 1,708 changes and
4,547 files Mochi's own page is 166 kB and the project list 139 kB, 125 kB of
each the viewer itself (`forge_page_size.sh` fails over 300,000 bytes). A view
fetches the parts it draws; Agents and Search fetch every change. Serve the site over http;
`file://` fetches are refused by the browser. Colours need Pygments at build
time; without it the code is plain and the script says so.

`tools/site_check.py SITE_DIR` opens every view in Firefox under Marionette,
waits for each to settle, and fails on a 4xx or 5xx response, an error the
page raised, or a view that never finished loading. It writes a screenshot of
each view. On the index it also checks the front README (below) and that
every image in it loaded.

The index (the project list at `/`) shows one project's README above the list,
`--front NAME` (default `mochi`), with its images and file links from
`NAME/raw/` (C30). The README's lines travel in that project's `summary.json`,
so a landing on another project, which lists mochi with `--listed`, keeps it.

A path written inside a file points at the repository, not at the page: the
viewer resolves relative `src` and `href` against the file's own directory,
sends images to `raw/` and other paths to that file's page, and leaves
anything absolute alone except `http(s)` links. Image files open as images,
with their source one click away. Only this site's own raw files are ever
loaded.
`tools/forge_view.py [REPO] [OUT.html]` is the single-project case. Routes
are hash routes: `#/tree/PATH`, `#/blob/PATH?line=ID&blame=1`, `#/changes`,
`#/change/N`, `#/history/PATH`, `#/conflicts`, `#/search?q=`, `#/proofs`.

`mogi import` records git's whole author header as the agent
(`Kiran <mail@…> 1796617674 -0500`) and `git <sha>` as the intent, never the
commit message (`Git/History.lean`, `importCommitInto`). The page shows the
author's name and a short sha until mogi records the subject.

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
- **Search is a snapshot's weak point.** The `search` query is proved, but a
  static page cannot run it for a needle nobody has typed yet. In a snapshot
  the page filters the `files`, `changes` and `blame` answers it holds and
  says so on the page; cross-project search on the index page covers paths
  and change metadata only. A live forge (C18) removes the caveat.
- **The decoder is strict.** `Json.parse` accepts exactly what the encoder
  prints (no whitespace, naturals only). That is all the round trip needs;
  clients use any JSON parser.
- **The viewer is a snapshot.** It reads answers written by
  `tools/forge_view.py`. Since C18, `mochid` also serves the same answers live
  at `https://mochi.kirancodes.me/api/forge/QUERY` (`docs/mochid.md`), and the
  page is rebuilt from the canonical store after each landing.

## Fast path and `forge bundle` (2026-12-06)

`mochi forge bundle` answers changes, files, conflicts and every live file's blame in one load. Its JSON is the four single answers' objects, with the blames as a list of `{"path","inode","hunks"}`; `Wire.decode_encode` covers it.

`Forge/Fast.lean` serves every query fast. The query reads the same source, gets the same answers and prints the same bytes.
- **Linear expansion.** The source comes from `srcOfF`, whose expansion of compact changes is linear. `srcOfF_eq` proves it equals `Src.ofF`.
- **Owner index.** Blame looks lines up in an owner index, (key, line id) ↦ first landed inserter. It is derived data, a function of the store and `main`. `ownerIx_get` proves a lookup equals `Repo.owner`, and so `answerIx_eq` proves the answers equal `Api.answer`.
- **Checkpoint.** The store loads through the checkpoint path. `serveC_eq` proves that on files `mochi` produced this prints exactly `Api.serve`.

On the dogfood store (Mochi's own repository, one change of about 75,000 edits), each query took about 100 s on the MBP. They now take about 2 s, and `bundle` with all 303 blames takes 2.5 s.
