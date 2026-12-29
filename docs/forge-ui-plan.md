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

**How long the site answer takes (C16, landspeed).** `siteJ` asked `reachB` once
per landing and store change (`staleBy`) and once per change, file and store
change (`diffOf`); on a 1,000-landing kitty prefix `mochi forge site` had not
finished after 28 minutes. `mochi forge site` now answers with `siteJF`
(`Forge/SiteF.lean`): each change's past is one breadth-first search
(`Agent/ReachF.lean`, `reachA_eq`: equal to `reachB` for every edge list), and
changes are found by id in a hash map. `siteJF_eq`: the answer is `siteJ`'s,
byte for byte, for every loaded state. 1,000 kitty landings: 107 s. Mochi's
own store (216 landings): 172 s, of which the landing replay (flags) is 53 s,
the diffs 59 s and the per-file history 30 s. `siteJG` (`Forge/SiteG.lean`)
then makes each change's written paths a hash set and groups each change's
line ops by path, once (`groupF_get`); `siteJG_eq`: still `siteJ`. Mochi's
store: 349 s before C16, 120 s now, output byte-identical (13.6 GB peak, as
before). What is left is the landing replay for the flags (52 s, quadratic in
a busy file's history: `cleanLF` rebuilds each written file's flattening at
every landing).

**The site answer on the thin store (C16-R-scale step 1, landspeed).**
`mochi forge site` answers with `siteJT` (`Forge/SiteT.lean`): the store
expanded thin (`storeOfT`, no op's past), each live file's path from one hash
map instead of a tree flattening per changed file (`pathIn_eq`,
`showKeyIn_eq`), and the full store expanded only for the replay that gives
the landing flags (`flagsOf`). `siteJT_eq`: `siteJT st (flagsOf st) = siteJ
st`. `mochi forge site --no-flags` prints `siteJT st none` (`landings` null);
`tools/forge_site.py` uses it when the full query fails, and notes it. On a
scratch copy of Mochi's store (216 landings, output byte-identical to the
previous binary): 120 s and 13.6 GB before, 86 s and 7.1 GB now; without
flags 31 s and 3.3 GB. The replay for the flags is now most of the time
(55 s), and goes with step 3.

**Builds that reuse the last one's diffs (C16-R-scale step 2, landspeed).** A
landed change's diff lines depend only on its past, and its past does not change
when the store grows by changes with fresh ids that no earlier change depends
on (`diffRows_append`, `Forge/SiteI.lean`). `mochi forge site-inc [--no-flags]
[--cache FILE]` prints `{"site": .., "cache": ..}`: the site answer and every
landed change's diff lines. Given the previous cache, it reuses an entry only
if the store's first ids are the ones the cache was written for and `checkB`
decides the conditions (fresh ids, no dependency on them, ids distinct);
`siteIncJ_eq`: the `site` part is `siteJT`'s whenever the cache, if it
decodes, was computed on the store's first changes, and `prev_cache`: a cache
`site-inc` printed reads back as computed. `forge_site.py --cache NAME=FILE`
keeps the file; `mochi-after-land` passes it when `/var/cache/mochi-site`
(or `MOCHI_SITE_CACHE`) exists and is writable. Measured without flags:
Mochi's store 31 s cold, 17 s after a build at landing 200; kitty 1,050
landings 21 s cold, 9.4 s after a build at 1,000; both answers equal the
full ones. What remains in a warm build is proportional to the repository,
not to its history (blames, declarations, the answer's own size), plus the
landing-flags replay when flags are on (55 s on Mochi's store), which C27-M
(b)'s table replaces.

**The landings' flags from mochid's table (C16-R-scale step 3, landspeed).**
mochid keeps `flagTab (storeOf st) (mainOf st)` (the landings that are not
clean, with their flags) in `.mochi-flags` beside the store (C27-M (b),
mochid2). `mochi forge site` and `site-inc` read it when it was kept for this
log and for all of `main` (`tabFor`), and rebuild every landing's flags from
it (`landT`: a landing without a row is `[clean]`), with no replay.
`Forge/SiteFl.lean`: `landings_replay` (the replay's landings are `main`'s,
each with `stepFlags`), `stepFlags_shape` (a clean landing's flags are
exactly `[clean]`), `landT_tab` (on a table that is the store's, `TabOK`, the
table gives `flagsOf st`), `serveSiteK_eq` (`mochi forge site` answers as
`serveSiteC`). Without a table, or with one for another log, the flags come
from the replay as before. The page build's snapshot copies the table first
(`mochi-project-env`), and `mochi-after-land` waits up to 20 s for mochid to
write it after a landing. Mochi's store with flags: 120 s and 13.6 GB at 223;
91 s by replay now; 35 s and 3.3 GB with the table; 17 s warm (`site-inc`
after a build at landing 200); answers byte-identical.

**Each file's history placed once (C16-R-scale step 4, landspeed).** A
landed change's diff is the placement run of its past's ops at the file, so
a cold build placed a busy file's history again for every change that wrote
it, through `LinesS.place`, which rebuilds the id list and the anchor list
for every op. `Forge/SitePl.lean`: `placeRunA` places in an array
(`placeRunA_eq`: it is `placeRun`); `buckets` lists each path's writers in
one pass (`buckets_get`); `chainGo` walks a file's landed writers in store
order, keeping the placement of the file's first `k` writers and extending
it to the first `m ≥ k` a writer's past starts with, then running the rest
of that past (`chainGo_ok`: each placement is its whole past's, when the
store's ids are distinct, which the build checks); `diffRowsF_eq`: the diff
lines are `diffRowsP`'s. `mochi forge site` answers `siteJP`
(`siteJP_eq`: `siteJT`), and `site-inc` answers `siteIncJF`
(`siteIncJF_eq`: `siteIncSpec`), placing only for the changes the cache
lacks. On Mochi's store the diffs part went from 30 s to 1.9 s (the build is
now the bundle, declarations and queue); kitty 1,000 landings from 20 s to
6 s cold. Answers byte-identical.
`Forge/SitePl2.lean`: `placeB` deletes without rebuilding the other lines'
pairs (`placeB_eq`: it is `placeA`), and the chain and answers are copied
over it (`serveSitePB_eq`, `serveSiteIncFB_eq`). Cold, no flags: Mochi's
store 18.8 s with flags (was 35 s), kitty 1,000 5.2 s (was 20 s), kitty 4,000
318 s (was over 79 min, stopped). Kitty 4,000's peak is 21.5 GB, in encoding
its 553 MB answer as a list of characters. `Forge/SitePl3.lean` writes the
answer into a string with `Json.encS` (`serveSitePS_eq`, `serveSiteIncFS_eq`):
Mochi 15.8 s and 2.5 GB, kitty 1,000 4.0 s and 2.1 GB, kitty 4,000 294 s and
19 GB, identical. The rest of that peak is the answer itself (every change's
whole snapshot of each file it wrote); a smaller answer is C16-R-scale (b).
That was wrong about where the peak was: `say s` is `.out s.toUTF8.toList`,
so `mochi forge site` printed the answer through a list of bytes (about 24
bytes a byte). `Forge/SiteOut.lean`: `siteText` and `siteIncText` give the
answer as a string, or the same actions when there is none
(`serveSitePS_text`, `serveSiteIncFS_text`), and `mochi forge site` and
`site-inc` write the string's UTF-8 bytes (`runStoreT`, `runProcT` in
`Main.lean`, `runStore` and `runProc` with no batch). Peaks: kitty 1,000
2.07 -> 0.56 GB, Mochi with flags 2.5 -> 1.6 GB, kitty 4,000 19 -> 5.1 GB;
outputs identical.
`Forge/SitePl4.lean`: placement on a cursor state (`CS`: ids and live marks in
flat arrays split at a cursor, the ids as a set, position hints for both
anchors), so an insert is a push after a short cursor move and a delete marks
one line (`placeD_ok`: the same arrays as `placeB`; `siteTextD_eq`,
`siteIncTextD_eq`). Kitty 4,000: 303 -> 178 s; Mochi with flags 13 s; outputs
identical.
`Forge/SitePl5.lean`: the cursor state with the set of ids before the cursor
(`CT`), so the down-context test is two set lookups and an anchor is searched
outward from the cursor (`placeT_ok`, `siteTextT_eq`, `siteIncTextT_eq`).
Kitty 4,000: 178 -> 81 s; Cove: 1,216 -> 448 s (peak unchanged, 25.4 GB: the
load and the answer text, not placement); outputs identical.
`Forge/SiteEnc.lean`: the answer written with a string that needs no escaping
appended whole (`strF`, `encF`, `lineSF`) and each line decoded from its stored
bytes (`rowJF`); `siteTextF_eq`, `siteIncTextF_eq`. Cove cold 448 -> 362 s, warm
`site-inc` after one landing 359 -> 246 s; kitty 4,000 81 -> 67 s; outputs
identical. Cove's warm build is now: load 46 s, answer built and written
(3.6 GB) most of the rest; its 25 GB peak is the load (the objects file as a
byte list) and the answer string.
`Forge/SiteHunk.lean` (C16-R-scale (b), Kiran 2026-12-10): each landed change's
diff as hunks with 3 lines of context (`hunkS`: the lines within 3 of an added
or removed line; `hunkS_chg`: every added and removed line kept; `hunkF_eq`);
`siteTextG_eq`, `siteIncTextG_eq`: the answers are `siteJTH (hunkRows 3)`, the
full answer with each change's rows projected. Answers byte-identical to the
box prototypes on Mochi, kitty 1k/4k and Cove; every change page identical in
Firefox (the viewer draws no kept line). Cove: answer 3.6 GB -> 718 MB, cold
362 -> 298 s, peak 25.4 -> 20.5 GB. Next: the hidden lines on demand
(C16-R-fileat).
`Forge/SiteLines.lean` (C16-R-pyparse): `mochi forge site --lines` prints the
answer's head (its `diffs` empty), then one line per landed change's diff
(`siteLinesG_eq`), which put back are the answer (`siteJTH_split`);
The original `site-inc --lines` kept the JSON diff rows described by
`siteIncLinesG_eq`. The non-lines JSON interface still uses that format.

The page builder now passes a private binary cache to
`site-inc --no-flags --lines --cache-out FILE`. The mapped renderer in
`Mochi/Shell/ForgeSite.lean` reuses the index only if the log matches the
previous prefix and the object prefix matches its stored checksum. A missing,
old-format or damaged index starts a cold build. The file is replaced by
rename after the complete pass. It is trusted local derived data, like the
kept flags table. Keep it outside the public web root.

* The suffix supplies new object offsets, metadata, writer lists and owners.
  The head tree uses tree edits from the change summaries.
* A file record depends on the inode, path and ordered main writers.
  It stores blame, raw bytes and declaration syntax. Resolved rows also
  depend on the ordered names and paths of each candidate group used by
  that file. A declaration introduced elsewhere can change an old use.
  Readers release the cache mapping after each 32 MiB window of records.
* A diff depends on its immutable change and current paths of its file keys.
  A landing's read and stale keys depend on the preceding main prefix.
  Names and flags are rendered against the current snapshot.
* `--assets-out DIR` writes raw files and blame JSON by inode and a
  `histories` file. The streamed bundle then has an empty blame array.
  The builder reinserts the encoded rows when writing `bundle.json`.
  It keeps Pygments output in `FILE.hl`, keyed by path, content and lexer
  version. The host needs no daemon checkout on this path.

The standard line stream still contains the complete answer. A conflicted
tree or document, or a request for flag replay without a matching table,
uses the existing full site query. `tools/forge_site.py` writes mochi's answer to a file
and reads it one line at a time, so Python never holds the whole answer; Mochi
and kitty 1k sites byte-identical to before (cached and not). That file is about
1 GB for a large project and TMPDIR on the server is a 63 GB RAM disk, so
`gather` is a context manager and removes it however its block ends -- return,
exception, or the SIGTERM the builder's unit timer sends (`tools/forge_site_tmp_test.py`;
before that, only one failure path removed it, and the leaked files filled /tmp
until the statement checker refused its checkout).
The build reads the landings' flags only from mochid's kept table
(`.mochi-flags`, `--no-flags` never replays); `--replay-flags` replays a store
without one (`forge_view.py` does, for local stores). `MOCHI_CALL_CAP` caps each
mochi call's address space (`mochi-after-land`: 20G), so one that outgrows it
fails alone.
`Forge/FileAt.lean`, `Remote/FileAtR.lean` (C16-R-fileat, step 2 of (b)):
`GET /api/forge/file-at/C/F[?from=A&to=B]` answers file `F` in change `C`'s own
snapshot (`fileAt`, the live lines of the placement `diffOf` makes), from the
daemon's grouped writers of that one file (`fileAtJF_eq`, `reply_ok`). The diff's
rows that are not removed are those lines (`diffOf_new`), so a change page draws
its hunks with their context and, asked, the hidden lines between them
("Show context", then ↓ 20 / ↑ 20 / Show all), as GitHub does. On Cove one
request takes 20 ms (median) and the daemon grows by 115 MB over 65 requests.
`forge_site.py --api NAME=URL` gives a project page its live forge.
`Forge/Follow.lean`, `Remote/HistoriesP.lean` (C16-R-follow, option (b)): a
path's history follows the path, not the inode. `Views.historyP` lists the
landed changes that wrote a file ever given a path at or under it (each place a
`mk` or `mv` op put it, under each path its parent was ever given), so a file
deleted and created again keeps its earlier changes, as a log of a path does in
other version control; `history_sub_historyP`: nothing `history` lists is lost.
`mochi forge histories-path` and `GET /api/forge/histories-path` answer every
live path's (`historiesPIx_eq`: one pass over the tree ops, the keys under each
prefix in a map, one lookup per single-key path); the site's history pages use
it. Mochi copy: coord/tasks.json 15 -> 89 changes.

**Plan: the site answer at any size (C16-R-scale and page-build cost; landspeed,
2026-12-10).** Measured with the per-part benchmark on scratch copies: Mochi
(216 landings) 120 s and 13.6 GB; kitty 1,000 landings 107 s; kitty 4,000
dies past 40 GB in the load alone, because `siteJ` is stated on `storeOf`,
the full store, whose line ops carry their `past` (size ~ ops × file size).
1. *Thin store.* Only the landing flags read a past (the replay's content
   backend: a delete kills the edges it saw). The diffs' placement
   (`LinesS.place`) reads ids and raw ops only, so no per-file pasts are
   needed after all. Done: `siteJT st fl` (`Forge/SiteT.lean`) answers on
   `storeOfT`, with the landings' flags given; `siteJT_eq`:
   `siteJT st (flagsOf st) = siteJ st`, where `flagsOf` is the full store's
   replay. `mochi forge site --no-flags` answers `siteJT st none` (`landings`
   null, as when the replay fails), for stores whose full expansion does not
   fit, until (3) gives the flags without it.
2. *Builds proportional to what changed.* A landed change's diff depends only
   on its past, which never changes; a file's history and blame change only
   when a landing writes it. `mochi forge site --since N` answers the parts
   that can differ from the answer at landing `N` (new changes' diffs, the
   histories and blames of files written since `N`, the new landings), with a
   theorem that `siteJ` is that answer merged into the one at `N`;
   `forge_site.py` keeps the previous answer beside the pages and merges.
3. *Landing flags from C27-M (b)'s table* (mochid2), proved equal to
   `flagged (replay S M)`, replacing the replay: the last full-store reader.
Each step is measured on the prefix curve (1k / 4k / 16.9k kitty landings)
against git's equivalent (`git log --name-only`, `git blame`, `git show`).
