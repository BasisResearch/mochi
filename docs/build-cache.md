# Shared Lake build cache (C15a)

Lake's build outputs (`.olean`, `.ilean`, `.trace`, `.c`, `.setup.json`, the `.hash`
files, and objects `.c.o.export`) are derived data (design §Lake integration, G7). They
are built once, stored by content, and every workspace with the same inputs fills its
`.lake/build` from the store instead of rebuilding: Mathlib's `cache get` for the whole
repo, with a proved use condition.

```
cd ws/<you>/spec
mochi build-cache get                       # from https://mochi.kirancodes.me/build-cache
mochi build-cache get --dir ~/.cache/mochi/build-cache   # a cache on this machine
lake build                                  # replays every module the cache filled
mochi build-cache put [--dir DIR]           # after a build: add this workspace's outputs
```

Every `get` also uses the machine's object cache (`~/.cache/mochi/cas`, `docs/disk.md`):
its records join the source's, blobs come from it first and fetched ones are kept there,
and outputs are placed by copy-on-write clones of checked blobs, so workspaces share
build outputs instead of copying them. `put` without `--dir` adds to that cache, by clone.

## The cache

A directory (served as static files beside the forge, `/var/www/mochi/build-cache` on the
box):

- `blobs/HH/HASH`: file bytes, addressed by their SHA-256.
- `index`: one record per line, append-only:
  `R KEY NI (PATH HASH)* ND (KEY)* NO (PATH HASH)*`. A record is one build step:
  `ins`, what it read (workspace paths with the SHA-256 of their bytes, and `@platform`);
  `deps`, the records it built on, by key; `outs`, what it wrote (paths under
  `.lake/build`, blob hashes). `KEY = sha256(ins, deps)`, so a key names exactly one set
  of inputs; outputs are not part of the key.

Each module has two steps, matching what Lake's own traces hash:

| step | `ins` | `deps` | `outs` |
|---|---|---|---|
| module `M` | `M.lean`, `lean-toolchain`, `lakefile.lean`/`.toml`, `lake-manifest.json`, `@toolchain` (C29) | the module steps of `M`'s in-package imports | `lib/lean/M.*`, `ir/M.c`, `ir/M.c.hash`, `ir/M.setup.json` |
| objects `M:o` | `@platform` (`System.Platform.target`), `@toolchain` (C29) | module `M` | `ir/M.c.o.*` |
| package `P` (C29) | `@toolchain`, `@platform`, `@pin/Q` for every package `Q` under `.lake/packages` | none | `@pkg/P/lib/lean/...`, `@pkg/P/ir/...` (in `.lake/packages/P/.lake/build`) |

`@toolchain` is the `lean --githash` of the Lean that builds the package, so entries of
different Lean versions live side by side in one cache and each workspace uses only its
own Lean's (`docs/multi-lean.md`).

Module outputs are portable: a cache filled on the box (x86-64 Linux) is valid on the
MBP (arm64 macOS) for every module step, and Lake replays those oleans; only the
object steps differ by platform.

## The statement and its proof (`spec/Mochi/BuildCache/`)

`Core.lean` is the pure core (`plan`, `putAppend`, the codec, `importsOf`, `units`);
`Proof.lean` proves, with no `sorry` or axioms beyond Lean's:

- **`valid_recorded`**: a key is `Valid` in a workspace when its entry's inputs are the
  workspace's and its deps are `Valid`. Then every input `Recorded` for it,
  transitively, has the workspace's hash: *a cache entry is used only when its recorded
  input hashes equal the workspace's.*
- **`get_sound`**: for *any* index text, every file `get` writes is an output of a
  `Valid` entry. A malformed, hostile or cyclic index can only make the plan smaller.
- **`plan_nodup`**: no path is written twice (entries are taken whole or not at all).
- **`plan_good_iff`**: on an `Ordered` index (each key's first record builds on earlier
  keys), the one-pass scan finds exactly the `Valid` keys.
- **`put_valid`, `put_ordered`, `put_get`**: `put` keeps the index ordered, and every
  record it computes is found by `get` in any workspace that agrees with the units'
  inputs, provided no two records share a key with different contents (no SHA-256
  collision among them). So a fresh workspace of the same tree gets every entry.

`get` also checks each blob's SHA-256 against the planned hash before writing it
(`blobOk`) and skips files already present with that hash.

Brute force first (`tools/build_cache_check.py SEED N`): random indexes with cycles,
duplicate keys, dangling deps and clashing outputs check `get_sound`, `plan_nodup`, the
good set (`⊆ Valid`, `= Valid` when ordered), plan completeness without clashes, and
put-then-get; mutating any of the three conditions makes it fail.
`tools/build_cache_check.py --traces spec` checks the import scanner (TCB below) against
the imports Lake recorded in every trace. `tools/build_cache_test.sh` runs put/get on a
small Lake package: a fresh copy rebuilds nothing, an edited module invalidates exactly
itself and its importers, a changed toolchain invalidates everything, corrupt blobs are
never written, and hostile index lines are ignored.

What is trusted is in `docs/TCB.md` (C15a): chiefly that Lake's trace for a module is a
function of the files recorded here, and that `put` runs after the outputs are fresh
(`put` rebuilds every already-built module, and each object, with `lake build` first).

## Measurements (Mochi's own `spec/`, change 42 + this work, Lean 4.34.1)

| | cold `lake build` | exes (`mochi mochid impl_check`) | total |
|---|---|---|---|
| box (32 cores), no cache | 40.3 s | 6.6 s | **46.8 s** |
| box, `get --url` (1.5 s, through Caddy) | 0.9 s | 0.6 s | **2.9 s** |
| MBP, no cache | 41.2 s | 7.4 s | **48.6 s** |
| MBP, `get --dir` local cache (1.7 s) | 2.9 s | 0.8 s | **5.4 s** |
| MBP, `get --url` from the box (66 s, home link) | 2.9 s | objects rebuilt | > cold |

On the box, the cache is 16× faster than a cold build. `put` of the whole repo takes
10–12 s (253 MB, 2,768 blobs) and later puts add only changed steps. Over the MBP's
home link the 253 MB download costs more than a 10-core cold build, so MBP agents share
a local cache directory (`--dir`), and the box's cache serves box-side workspaces;
Linux-built module entries were all valid on macOS (257 of 257), only objects were
rebuilt.

## Not done yet

- Executables and the C shim are relinked (under a second); they are not cached.
- The box's cache is filled after each landing by `mochi-build-cache-fill`, once the lead
  deploys it (C15a-D1; see "Closing C15a" below). Until then it is filled by hand.
- Garbage collection and toolchains: `mochi build-cache gc --budget SIZE` and `mochi toolchain gc` (C29, `docs/multi-lean.md`).
- Blobs are not compressed in transit (Caddy compresses only text types).

## Closing C15a (multilean, 2026-12-09)

What the board's done-when still needs, and how:

1. **No rebuild at all.** The last end-to-end check (C29-R1, change 180) placed 2,592 files
   and Lake then rebuilt 3 modules, because head had moved since the cache was filled
   (change 178). The test: on the box, fill the cache from a scratch checkout of head H;
   on the MBP, with an empty machine cache, make a fresh workspace at H, run `get`, then
   `lake build`, which must compile nothing (no `Built` line for a module; executables are
   relinked, as above). Any module it does compile is a bug to find and fix (an input the
   key misses, or an output `put` doesn't record).
2. **Keep the cache at head.** A fresh workspace is on head, so the cache must have head's
   entries: fill it after landings. Proposal (C15a-D1): a systemd unit beside
   `mochi-after-land`, triggered by the same path unit. It runs `get`, `lake build` (only
   the modules the landing changed) and `put` in a scratch checkout of head, under `nice`,
   one run at a time, and repeats while the log keeps changing. It is installed by the
   deploy's install step, idempotent, like `install-lean-versions.sh`. It talks to the
   store only through a snapshot (`mochi-project-env`), never to mochid.
3. **The cache is a function of the log**, in `spec/Mochi/BuildCache/Log.lean`. Lake is
   modelled as a parameter `build : Tree → List Step` whose records name only inputs from
   the tree they were built from (Lake's trace hashing, already in `docs/TCB.md`). The
   cache the after-land unit builds is `cacheOf build ts`: `putAppend` folded over the
   trees it filled from, in landing order. Statements, brute-forced first by extending
   `tools/build_cache_check.py`:
   - `cacheOf_sound`: from any workspace, `get` uses an entry only when its inputs are the
     workspace's (`get_sound`, which holds for every index);
   - `cacheOf_complete`: for every tree `t` in `ts`, a fresh workspace of `t` gets every
     record `build t` produced. Entries are only appended, so a later landing never takes
     an earlier change's entries away; this needs the existing no-collision assumption
     (keys are hashes of their inputs);
   - `cacheOf_snoc`: one run of the unit after a landing is `cacheOf` of the log with that
     landing's tree appended, so running per landing or catching up several at once gives
     the same cache for the trees it filled from.

   Eviction (`build-cache gc`, C29) keeps soundness (every index is sound) but drops
   completeness for evicted entries; the statements are about a cache that hasn't been
   collected since those changes were filled.
4. **Measure** cold and cached builds of head on the box again, with zero rebuilds.

### Results

1. **No rebuild: done.** Head (change 202) was filled on the box. Then, in a fresh workspace
   at 202 with an empty machine cache, `get` placed 3,675 files from 612 valid entries,
   and Lake compiled **no module** for the default targets and all 15 executables. A
   first try still compiled one module, `Mochid`: the root of an executable that the
   filling checkout had not built, since `put` records only what was built. So the fill
   builds every `lean_exe`. Entries record the hashes of `lakefile.lean` and
   `lake-manifest.json` among their inputs, so an edit to the lakefile invalidates every
   entry. That is sound but coarse, and filling after every landing absorbs it.
2. **Filled after landings: written and tested, to be deployed** (C15a-D1).
   - `tools/site/mochid/mochi-build-cache-fill` runs as mochi from
     `mochi-build-cache@.path/.service`, installed by `install-build-cache.sh`, which
     `deploy-from-mochi.sh` and `install.sh` run.
   - It checks out head from a snapshot and builds the default targets and every
     executable with the pinned Lean in `/opt/mochi-lean`, in a build directory kept
     between runs. Then it runs `put --no-build` into the served cache and appends a line
     to `/var/lib/mochi/build-cache-fill/fill.log`.
   - Tested on the box as mochi against a scratch cache: the first run took 89 s (612
     records, 320 MB), and a run with nothing new took 15 s and added 0 records.
   - A fresh workspace at change 204 with an empty machine cache then got all 612
     entries, and Lake compiled no module (2.3 s for all 581 jobs).
3. **The cache is a function of the log: proved** (`spec/Mochi/BuildCache/Log.lean`, axioms
   `propext`, `Classical.choice`, `Quot.sound`). `cacheOf build ts` is the cache filled
   from trees `ts` in order.
   - `cacheOf_snoc`: one fill after a landing appends that tree.
   - `cacheOf_sound`: from any workspace, an entry is used only when its inputs,
     transitively, are the workspace's.
   - `cacheOf_complete`: for every tree it was filled from, a fresh workspace of that
     tree finds every record of its build in `get`'s good set. It assumes `Faithful`
     (Lake records the tree's own inputs; trace hashing in `docs/TCB.md`) and no key
     collision.
   - Brute force: `tools/build_cache_check.py --log SEED N` agrees on 40,000 logs. A build
     that misrecords an input breaks completeness on about 80% of them.
4. **Measured on the box** (32 cores, change 202), default targets and all 15 executables:

   | | time | Lean modules compiled |
   |---|---|---|
   | cold | 61.8 s | all |
   | `get` (empty machine cache) + build | 15.4 s + 2.2 s | 0 |
   | `get` (warm machine cache) + build | 2.1 s + 2.2 s | 0 |

   The 2.2 s is linking and compiling the executables' C, which are not cached.

### The first fill on production (change 226)

The fill unit went live with the lead's deploy (C15a-D1). Its first run after change 226
took 76 s, but a fresh workspace at 226 still compiled 18 modules. Cause: some `.olean` files
embed their source's absolute path (`Mochi/Git/Object.olean` names
`/var/lib/mochi/build-cache-fill/build/...`), so the fill directory's copies differ from the
cached ones for the same inputs, which came from an earlier hand fill in another directory.
The cache keeps the first record for given inputs. So the modules the fill rebuilt were
recorded with import hashes (Lake's `importAllArts`) taken from the fill's own copies, which no
fresh workspace has.

Fix: the fill now runs `mochi build-cache get --dir $CACHE` in its build directory before
`lake build`, so it always builds on the cache's own outputs (safe with hard links: Lean
replaces outputs rather than writing into them, `linkSafe`). The 34 bad records were removed
from the served index by hand under its lock (backup: `/var/lib/mochi/build-cache-fill/index.bak-226`),
and the patched fill recorded 34 good ones. Then a fresh workspace at 226 with an empty machine
cache: `get` 28.6 s (3,820 files from 637 records), `lake build` of the default targets and all
15 executables 2.3 s, **0 Lean modules compiled**. The theorems are unaffected: they say which
record is used for which inputs, and Lake's trace check of the outputs is in the TCB.

### C15a-R1: `put` keeps the cache consistent (multilean, 2026-12-10)

The 226 fix made the fill safe, but any other `put` from a build not started from the cache
(an agent's `build-cache put` after a cold build, a hand fill) could poison the cache the same
way. Precisely: Lean stores a module's messages (linter warnings) with its absolute source
path, so a module with a warning gives a different `.olean` in every directory. Traces and
`.setup.json` also name directories, but Lake does not compare them across builds; a toy
package shows both (`tools/build_cache_test.sh`, the C15a-R1 case).

`put` now appends `putAppendC` (`spec/Mochi/BuildCache/Consistent.lean`): a build step whose
key the cache already has with other compared outputs (all but `.trace` and `.setup.json`) is
*divergent*, and it and every step built on one are left out. `put` says how many it left
out, and why. Proved (standard axioms):

* `putAppendC_consistent`: every dependency of a record it adds is served, by the index after
  the put, with exactly the outputs this build used for it, so a workspace that gets both does
  not rebuild the dependent;
* `putAppendC_sub`, `putAppendC_ordered`: its records are some of `putAppend`'s (so
  `put_valid` holds for them) and the index stays ordered (so `get` finds them, `put_get`);
* `putAppendC_eq`: a build with no divergent step (one started from the cache's outputs) adds
  exactly what `putAppend` adds, so nothing is lost for good: `get`, build, `put` again.

Brute force first, `tools/build_cache_consistent_check.py`: random import graphs, modules
with and without paths in their outputs, edits, builds from scratch in four directories or
from a `get`, 3 seeds × 20,000 runs, 0 placed modules Lake rebuilds and 0 inconsistent
records; with the old `putAppend` (`--old`) 2,332 runs place one. On the toy package the old
`put` gave a fresh copy that rebuilt `P.B`; the new one leaves the two steps out, and after
`get`, build, `put` the fresh copy rebuilds nothing.
