# Forge UI plan (C16; Kiran, 2026-12-07: "more githublike? or beyond github maybe?")

## GitHub parity

- Repository home: the README rendered, the file tree, and the latest landings.
- File view with syntax highlighting and line numbers. Blame toggles per line.
- Change pages: what a change edited (a diff against its base), its deps, its agent and its intent.
- History per file and per directory.
- Search box backed by `mochi search`.

## Beyond GitHub: what only Mochi knows

- **Provenance on every line:** which agent wrote it, with what stated intent, in which change. These come from `blame` and `who`, which are already proved.
- **Landing timeline:** each landing with its flags. Stale landings show what they read and which change moved it. Conflicted landings show their resolution.
- **Conflicts as data:** every side shown together, each attributed to its change, plus how it was resolved and by whom.
- **Read sets:** what an agent looked at before it landed, so a reader can judge a stale flag.
- **Declaration view** (C9, later C17 with elaborated facts): definitions, uses, the proof dependency graph, and the history of a declaration across renames.
- **Proof status:** pinned statements, the axioms used, the open `sorry`s as a claimable queue (P6), and proof-check reports.
- **Formalization progress tab,** computed by Mochi from its own repository: theorems, open obligations, and how much code is unverified (from docs/TCB.md).
- **Live:** once `mochid` exists (C18), the page reads the canonical store and updates on each landing, so it no longer needs a regenerated snapshot.

## Rules

- The viewer stays an untrusted client. It renders forge answers and computes nothing the forge does not answer.
- Every new view gets a forge query with its proof, following the pattern in docs/forge-api.md.

## Kiran's additions (2026-12-07)

Kiran: "beyond github iterate etc. trans theme github style stylised outline of mochi logo also etc? also forge right mutliple rpojects etc"

- **Look:** GitHub-style layout and density, in a **trans-flag theme**. Light blue `#5BCEFA`, pink `#F5A9B8` and white are the accents, with readable light and dark modes.
- **Logo:** a stylised outline (line-art) version of the mochi logo (`assets/mochi-logo.svg`) for the header and favicon. The full-colour logo stays for the README.
- **Many projects:** the forge hosts many Mochi repositories, like a GitHub organisation. That means a project list at `/`, each project at `/<project>/` with all the views above, and cross-project search. Kiran's other repositories come in through mogi (C6/C7) and later live in `mochid` (C18).

## Built (C16, agent c16-forge-ui, 2026-12-07)

**The queries.** Each new view is a proved query in `spec/Mochi/Forge/Views.lean`
over the same `Src`/`Faithful`/`Good` discipline as C8, printed by
`mochi forge` and listed in docs/forge-api.md:

| View | Query | Theorems |
| --- | --- | --- |
| directory listing | `tree [DIR]` | `mem_entries`, `entry_file`, `entry_dir`, `entry_complete`, `childAt_iff` |
| history per file and per directory | `history PATH`, `histories` | `mem_history`, `history_sound`, `mem_histories` |
| change page (what it edited) | `change N` | `change_edits_sound`, `mem_insIds`, `mem_delIds` |
| search | `search NEEDLE` | `searchLines_sound`, `searchLines_complete`, `mem_searchPaths`, `occurs_iff` |
| raw files (README images, downloads) | `raw PATH`, `raws` | `raw_denotes`, `raw_conflicted`, `checkout_raw`, `mem_raws` |

`bundle` also carries every directory's entries, so one load draws the whole
tree. No `sorry`, no new axiom, no `native_decide` (`#print axioms` at the
foot of `Views.lean`). Evidence: `tools/forge_check.py` checks each new
answer against its independent model (40 repositories, 272 states).

**The page.** `viewer/forge.html` is a GitHub-style layout (Primer-like: white
canvas, `#f6f8fa` boxes, `#d0d7de` borders, the system font stack, a repo tab
bar with counters, a Code button with the clone command) with the trans flag
as an accent only: a swatch under the wordmark, the pink active-tab underline,
and a muted cyan-blue for links, focus and the Code button. Light is the
default theme whatever the operating system says; dark and follow-the-system
are behind the toggle. The header mark and favicon are
`assets/mochi-logo-outline.svg`, a line-art version of the logo.

**Beyond GitHub (2026-12-07).** The polish pass added, on top of GitHub
parity: a provenance band on every line with the change, agent and intent on
hover; `sorry` and flag markers in the gutter; a declaration outline with
jump, from the forge's own declaration index; landing flags, read sets and
stale witnesses on the change page, collapsed; conflict sides; an agents page;
and a proofs page with per-directory counts, the obligation queue and the
unverified shell. Colours come from Pygments at build time (Lean 4 included),
so a docstring is a docstring. Lines select with a click, a range with
shift-click, and the permalink button copies the URL. `docs/forge-design.md`
has the principles, the information architecture and the inventory.

**Page weight.** Blames are not in the page. Each file's blame is its own JSON
next to it, fetched when that file is opened; what a change edited is another;
`raw/<path>` is the file itself, byte for byte, so a README's images load and
anything can be downloaded; and `bundle.json` holds everything for the
Download bundle link and for the search box. Mochi's own repository is a 205 kB
page, 4 MB of raw files and a 6.6 MB bundle that only a content search
fetches. Relative links inside a file resolve against that file: images to
`raw/`, other paths to that file's page.

**Many projects.** `tools/forge_site.py OUT NAME=REPO ...` writes the project
list at `/` and each project at `/<project>/`, every page self-contained.
Cross-project search on the index covers paths and change metadata (each
project's own `files` and `changes` answers); line search is inside a project,
where the forge's `search` query answers it.

**What `mogi import` loses.** A git-imported change carries git's whole author
header as its agent (`Kiran <mail@…> 1796617674 -0500`) and `git <sha>` as its
intent; the commit message is dropped (`Git/History.lean`,
`importCommitInto`). The page shows the author's name and a 7-character sha,
and will show the subject once mogi records it.

**What is still missing, and why.** The landing timeline, flags, read sets and
the gate report need the CLI to run the landing engine (forge-api.md ‘Gaps’);
the formalisation tab is forge `search` over proof markers until C17's fact
extractor gives it `obligations` and `gateReport`; and in a static snapshot
the search box filters the answers the page holds, labelled on the page,
until `mochid` (C18) serves the proved query live.
