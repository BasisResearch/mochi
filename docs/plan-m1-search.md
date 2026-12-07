# C9: search beyond the filesystem (m1-search, 2026-12-04)

Plan-m1 §5. Code in `spec/Mochi/Search/`; command `mochi search …`.

## What is indexed

| Query | Answer | Spec (`Search/Spec.lean`) |
| --- | --- | --- |
| `blame PATH`, `who ID` | per line: the change that inserted it, its agent and prompt hash (`Meta`) | `Produced`, `firstProducer` |
| `defs NAME` | declarations NAME names (suffix by components) | `Matches` |
| `uses`, `used-by NAME` | declarations it mentions / that mention it | `Uses` |
| `deps`, `dependents NAME` | transitive closure: what a proof depends on, what depends on it | `DependsOn` |
| `sorries`, `sorry-deps NAME` | obligations, and the ones NAME depends on | `HasSorry` |
| `history NAME A B` | lines of NAME added/removed between landed changes A and B, each with provenance | `Added` |

Declarations are line-id sets, not text ranges, so a declaration's history and
blame follow its lines through edits and renames. The extractor
(`Search/Lean.lean`) is syntactic and is the definition: comments and strings
stripped, `namespace`/`section`/`end`/`open` tracked, doc comments attached to
the next declaration, and `Uses` resolved with Lean's lookup rule (prefixes of
the current namespace and of the declaration's own namespace, plus opens).
Known limits, by design of a text-only extractor: dot notation on terms
(`h.trans`) is not resolved, and a local that shadows a global name counts as a
use. Elaborated facts (`Spec/Facts.lean`, `lean4export`) are the later
refinement.

## Theorems (`Search/Proof.lean`, `Search/Proof/*.lean`)

Index = f(log):

- `index_eq_f_log`: the index is `Index.build ∘ Source.ofState` of what `Cli.load` replays from the two files.
- `loadIx_eq`: the provenance index maintained record by record during replay (what a checkpoint would keep, cf. C4) equals the one built from scratch.
- `fastSource_twin`, `search_twin`: on twin repositories (`Fast.TwinInv`) the fast binary's source, at the head and at every change, is the reference source, so `mochi search` answers from exactly that index.

Queries, each an `↔` with its spec: `who_eq`/`who_loaded` (first producer in log order; change ids are unique in every loaded state, `changesOf_nodup`), `who_sound`, `who_complete`, `who_unique` (exact under unique line ids), `blame_eq`, `mem_defs`, `mem_uses`, `mem_usedBy`, `mem_deps`, `mem_dependents` (via `mem_reach`: the worklist walk is transitive closure), `mem_sorries`, `mem_sorryDeps`, `mem_declDiff_added/removed`.

No `sorry`, `axiom` or `native_decide`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

## Evidence

- Brute force first: `lake env lean Mochi/Search/Check.lean` compares every query with a direct reading of its spec on 300 random Lean-like sources (1869 declarations, 2477 use edges): 0 mismatches.
- On a repository of the whole `spec/` tree (~3000 declarations) each query takes ~0.4 s, dominated by loading and extraction.

## TCB

One shell change: `main` runs `search ARGS` as one process of Q7's store protocol (`runProc` from `.bootO`) with no batch; its messages are `Search.run` on the bytes the boot reported, so a search sees the recovered store and never writes a change (listed in `docs/TCB.md`).

## Open

- `UniqueIns` (no line id inserted twice) is a hypothesis of `who_unique`; it holds for stores built by `mochi` (ids from `nextId`) but is not yet proved from `Built`.
- The declaration index is rebuilt from the head on each query; incremental maintenance per landed file could reuse the C4 checkpoint.
