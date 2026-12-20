# Measuring the per-declaration redesign

The scripts behind §13 and §14 of `docs/decl-redesign.md`. They only read: no
landing, and — except for two one-off `mochi clone` calls — no request to the
production server.

`leanparse.py` is a Python port of `spec/Mochi/Search/Lean.lean`'s declaration
extractor (`scan`, `rawTokens`, `classify`, `PState.step`, `fileDecls`, and
`Decl.scopes` for name resolution), plus what `Search.Decl` does not record and
the interface hash of `docs/decl-redesign.md` §4 needs: a declaration's
attribute words and its signature/body split.

**Differentially tested against `Search.fileDecls` itself.** `DeclDump.lean`
prints the reference extractor's output for the files named on its command line:

    cd spec && LEAN_PATH=.lake/build/lib/lean lean --run \
      ../tools/decl_measure/DeclDump.lean Mochi/Decl/StaleD.lean ... > ref.tsv
    python3 tools/decl_measure/diffcheck.py ref.tsv

On 14 files covering 335 declarations — including `Search/Lean.lean` (the
extractor itself), `Impl/Agent/Decls.lean` and the attribute-heavy
`Disk/Mmap.lean` and `Disk/HeadRead.lean` — the port agrees exactly on every
declaration's name, kind, `line` and line count.

Two limits of that test, stated so the coverage is not overclaimed: it runs
interpreted (`lean --run`), so it is slow and was run on a sample rather than
the whole tree; and it cannot cover the port's two *extensions* — attribute
words and the signature/body split — because `Search.Decl` records neither, so
there is nothing to compare them against. Those remain unverified, and a
reference for them has to come with the extractor itself.

## Running

    mochi clone https://mochi.kirancodes.me prod-store     # Mochi's own store
    mochi clone https://mochi.kirancodes.me/kensa kensa-store
    mochi log -n 100000 --json > log.json                  # inside prod-store
    curl -s https://mochi.kirancodes.me/mochi/bundle.json > bundle.json

`bundle.json` is only used for its inode-to-path map at head; inodes of files
no longer live at head come back unknown and are reported as such.

| script | §  | what it answers |
|---|---|---|
| `reach.py` | 13 | how many of the last 200 landings touch a `.lean` file at all |
| `structure2.py` | 13 | declarations per file, context-unit share, proof-body share |
| `readsets.py` | 13 | arm F (import closure) against arm I (declarations named), per landing |
| `perdecl.py` | 13 | the same per declaration, and the dependents term of bound (e) |
| `kensa.py` | 14 | whether L367 and L374 changed the same declarations |
| `kensa2.py` | 14 | what kind of declarations overlapped, and what P4 would resolve |

`kensa.py` and `kensa2.py` read file texts fetched beforehand with
`mochi show --at N PATH` from inside the kensa clone, into
`kensa/<change>/<path with / replaced by _>`. That subcommand answers from a
local store, which `mochi show N`, `blame` and `history` do not — they all
require `--remote`. One call replays the store and takes about 96 s.

## The review counterexamples

`ReviewCounterexamples.lean` proves the two mechanical findings of the
2026-12-20 specification review that bear on
`spec/Mochi/Decl/Statements.lean`:

    cd spec && LEAN_PATH=.lake/build/lib/lean lean \
      ../tools/decl_measure/ReviewCounterexamples.lean

- `leLexFst_cannot_separate` (no axioms): the old tie-break held in **both**
  directions between the two longest valid alignments of `[A] → [A,A]`, so
  `CanonicalUnique` was false. Fixed by ordering both components (`leLex`).
- `both_valid_and_longest`: both of those plans are valid and no valid plan is
  longer, which is also why the old `UnitStable` was unsatisfiable for any valid
  planner — it demanded `[(0,0),(0,1)]`, and `validPairs` rejects it.

Keep these: they are the regression tests for two statements that were false.

## The 200-landing arm

`wm.py` is the completed W-M measurement (§18): per landing, the interface write
set from its before/after text, the declarations its changed declarations name,
and the stale flag under arms F, I and I−. It reads texts fetched beforehand into
`wm/text/<change>__<path with / as _>` with `mochi show --at`.

**Fetch them one at a time.** One `mochi show --at` on the production clone
replays the whole store and **peaks around 10 GB** — an early RSS reading of
3.5 GB is misleading, and six concurrent ones OOM-killed another agent's linker
on 2026-12-20. The driver that collected this data holds one worker and refuses
to start another unless 24 GB is available.

`upper.py` computes arms F and I-upper for **all 60** Lean landings with no
replay at all, by bounding arm I with "an unseen landing wrote a file holding a
declaration this one reads". Prefer it when the question is granularity alone.

## The Kensa arm (§19)

`kensa_tree.sh` walks `/kensa/api/forge/tree/DIR` to build an inode-to-path map;
`kensa_reach.py` and `kensa_struct.py` then answer §19 from that map plus
`mochi log --json` on a local clone and the files fetched at head from
`/kensa/api/forge/file-at/415/<inode>`.

Note the project prefix. Mochi's tree is `/api/forge/tree/DIR` and Kensa's is
`/kensa/api/forge/tree/DIR`; asking for Kensa's data at Mochi's path returns
**Mochi's tree with a 200**, not an error, so a wrong URL yields plausible but
wrong numbers rather than a failure.

These endpoints are cheap — about 2 s per `file-at` and no store replay — unlike
`mochi show --at`, which replays the whole store and peaks near 10 GB. Prefer
them for anything that only needs file contents at a change.
