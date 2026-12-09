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
- The box's cache is filled by hand (`mochi build-cache put --dir /var/www/mochi/build-cache`
  in a built checkout). Filling it after each landing belongs in `mochi-after-land`;
  that is the lead's call.
- Garbage collection and toolchains: `mochi build-cache gc --budget SIZE` and `mochi toolchain gc` (C29, `docs/multi-lean.md`).
- Blobs are not compressed in transit (Caddy compresses only text types).
