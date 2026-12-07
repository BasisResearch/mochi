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
