# Forge design (C16)

What the forge looks like and why. `forge-ui-plan.md` is the task;
`forge-api.md` is the API every view reads.

## Principles

1. **Quiet first, depth on demand.** The first screen is the one a GitHub
   reader already knows: files, the latest landing, the README. Everything
   Mochi knows that git does not is a hover or a click further in. Overview,
   then zoom and filter, then details on demand (Shneiderman, *The eyes have
   it*, VL 1996).

2. **A view answers a question someone actually asks.** Sillito, Murphy and
   De Volder catalogued the questions programmers ask during change tasks
   (FSE 2006); Fritz and Murphy found most answers need several kinds of
   information joined, which is tedious by hand (ICSE 2010). Each page below
   names its question. A view with no question stays out.

3. **Labels carry scent.** Developers predict the value of a link from its
   label before they click, and predict badly when labels are thin (Niu,
   Mahmoud and Bavota, ICSE 2011; Piorkowski et al., FSE 2016). Rows say
   agent, intent and change, never a bare id.

4. **Provenance is always there, never loud.** Every line carries the change
   that inserted it, its agent and its intent, proved by `blame_sound` and
   `blame_unique`. It shows as a colour band at the left edge, with the
   detail on hover. Reviewers' hardest task is understanding a change
   (Bacchelli and Bird, ICSE 2013), and provenance moves review decisions
   (Singh et al., FSE 2026).

5. **History at the grain of the thing in front of you.** History slicing
   made per-line history the useful unit (Servant and Jones, ASE 2011, FSE
   2012). A path, a directory and a line each have their own history here.

6. **A proof is a document.** Alectryon showed a mechanised proof reads
   better when its state sits beside its script (Pit-Claudel, SLE 2020), and
   doc-gen4 gives Lean readers declaration pages with search. A Lean file
   here carries its declarations, their `sorry`s and what they use.

7. **The view is molded to the file.** Moldable tools let the reader pick the
   lens the object deserves (Chiş et al., Onward! 2015, SLE 2014). Markdown
   renders, an image is an image, Lean gets an outline, everything else is
   lines.

8. **Recognition, not recall** (Nielsen, CHI 1994). Change ids are chips and
   links, flags are words, a sha is seven characters with the rest on hover.

9. **Static, and honest about gaps.** Every number is a forge answer, copied
   into static files at build time. The page joins and renders, and computes
   no fact of its own. Where an answer is missing, the page says so instead
   of guessing.

## Pages, and the question each answers

| Page | Question |
| --- | --- |
| `/` | What does this forge hold? |
| `/<project>/` | What is this project, what landed last, what does the README say? |
| tree | What is in this directory, and who touched it last? |
| file | What does this file say, who wrote each line, and why? |
| file, outline | What does this Lean file declare, and what is unproved? |
| change | What did this change edit, what did it depend on, what did it read? |
| landing | Did it land clean, or stale or conflicted, and against what? |
| history | What landed under this path, in what order? |
| conflicts | What is not clean on main, and what are the sides? |
| search | Where does this text live, and who wrote it? |
| proofs | How much is proved, what is open, and who is holding it? |
| agents | Who works here, and what have they landed? |

## What Mochi knows, and where it shows

| Data | Query | Where it surfaces | Disclosure |
| --- | --- | --- | --- |
| Intent and agent per change | `changes` | change rows, blame, the latest-landing bar | first screen |
| Dependencies (causal past) | `changes` | change page | first screen of that page |
| Write set (keys) | `changes` | change page | one click |
| Per-line provenance | `blame` | colour band on every line | band first, detail on hover |
| What a change edited | `forge site` `diffs` | change page, inserted and deleted lines | one click |
| Landing flags (stale, conflicted) | `forge site` `landings` | marker on the change row and the lines it wrote | marker first, witness on hover |
| Stale witnesses (which change, which paths) | `forge site` `landings.stale` | landing section of the change page | one click |
| All but the newest changes, listings, progress | `forge site`, cut up as `part/` (docs/forge-api.md) | fetched by the view that shows it | when it is opened |
| Read sets | `forge site` `landings.reads`, as `reads/<id>.json` | landing section of the change page | one click |
| Conflicts on main | `conflicts` | conflicts page, file header, tree row | first screen where it applies |
| Conflict sides | `forge site` `conflictSides` | conflicts page, per file | one click |
| Declarations, kind, line | `forge site` `decls` | file outline, jump | one click (a panel) |
| What a declaration uses | `forge site` `decls.uses` | outline entry | hover |
| `sorry` per declaration, and the counts | `statements/NAME-sorry.json`: Lean's list of declarations that depend on `sorryAx` (`leanfacts sorries`, written by `mochi-statement-check`), never the text | gutter marker, outline, proofs page, with the change it was checked at; "not checked" without one | marker first |
| Obligation queue and holders | `forge site` `obligations` | proofs page | first screen of that page |
| Proof progress per directory | `forge site` `progress` | proofs page | first screen of that page |
| File bytes | `raws` | `raw/`, images, downloads | invisible, it just works |
| Path and directory history | `history`, `histories` | history page, tree rows | one click |

Not surfaced yet, and why:

- **The agent event log** (`.mochi/events.jsonl`: landings, flags, conflicted
  paths, `land_retry`, resolutions, timestamps) is written by the agent CLI,
  not answered by a forge query. It stays out until it has one.
- **C14 declaration read sets and P4 proof-irrelevant merges** land with C14;
  the landing section has a place for them.
- **C17 elaborated facts** (statement hashes, axioms, pins) replace the
  declaration text index on the proofs page and in the outline.
- **Landing cost and merge-heads** are engine data with no query yet
  (`forge-api.md`, Gaps).

## Not overwhelming

Three rules keep the depth from taking over. A Mochi-only element is a
marker, a chip or a band until the reader asks for it. Any panel that is not
the file, the tree or the README starts closed. A page never shows two
competing views of the same thing at once.
