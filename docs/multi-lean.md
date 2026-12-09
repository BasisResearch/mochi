# Multi-Lean: projects on several Lean versions, one disk (C29)

Kiran 2026-12-09: "mochi should also nicely port across lean versions; multi-lean support
without nuking our hard drive space".

There are three parts. Mochi's own spec moves across Lean versions with a check per
version and a one-landing bump (`docs/lean-bump.md`). The Lean projects Mochi hosts share
build outputs and toolchains across workspaces and versions, under a disk budget (this
page). And the disk use was measured ("Measured" below).

## Where the disk goes, and what is shared

A Lean workspace's disk is its sources, its dependency packages' checkouts
(`.lake/packages/P`, git trees), its build outputs (`.lake/build` and
`.lake/packages/P/.lake/build`: `.olean`, `.ilean`, `.c`, traces), and a toolchain
(~2.7 GB). Plain per-workspace `.lake` directories repeat the outputs in every workspace:
a Mathlib project is ~8 GB of them.

| What | Stored | Shared by |
|---|---|---|
| Toolchains | once per machine, by elan (`~/.elan/toolchains`) | every workspace on that Lean; nothing in Mochi copies one |
| Build outputs (the package's own and every dependency package's) | once per machine, as blobs by SHA-256 in the machine cache (`~/.cache/mochi/cas`, C15a) | every workspace with the same inputs: placed by copy-on-write clone (APFS, btrfs, XFS) or, for `.olean`/`.ilean` on ext4, a hard link |
| A file byte-identical across Lean versions | once (the blob's name is its hash) | every version. Rare in practice: an `.olean` carries the Lean githash in its header, so none is identical across versions; some `.ilean` and `.c` files are |
| Sources, package checkouts | per workspace (Mochi's workspace files are clones of the same cache, `docs/disk.md`) | |

## Build outputs keyed by toolchain

Every cache entry records `@toolchain`, the `lean --githash` of the Lean that built it
(`withToolchain`, `Mochi/BuildCache/Multi.lean`), as well as C15a's inputs (the sources,
`lean-toolchain`, lakefile, manifest). `get` uses an entry only where every recorded
input is the workspace's, so an entry built by one Lean is never used under another,
whatever the `lean-toolchain` file says: an alias such as `stable`, `ELAN_TOOLCHAIN`, an
elan override, a reinstalled toolchain.

Dependency packages (Mathlib, Batteries, Aesop, ...) are one entry each (`pkgSteps`).
The inputs are `@toolchain`, `@platform` and `@pin/P` for every package checked out under
`.lake/packages` (its `git rev-parse HEAD`). The outputs are the package's `lib/lean` and
`ir`, recorded as `@pkg/P/...` and placed in `.lake/packages/P/.lake/build`. `put` adds
package entries only when `lake build --no-build` says everything is up to date. So a
Mathlib project's first workspace on a machine fills the cache once (from Mathlib's own
cache, `lake exe cache get`, or a build), and every later workspace on the same Mathlib
and Lean gets the ~8 GB as clones or links.

```
cd ws/<you>                  # a Lake package; for Mochi itself, ws/<you>/spec
lake env true                # Lake clones the packages at the manifest's revisions (no build)
mochi build-cache get        # the machine cache (and the server's, for Mochi), every package included
lake build                   # replays what get placed; builds only what changed
mochi build-cache put        # share a new build with the machine
```

## The disk budget

```
mochi build-cache gc --budget 40G [--dir D] [--pin-hours 24] [--dry-run]
mochi toolchain status [--root DIR]...
mochi toolchain gc --budget 12G [--root DIR]... [--dry-run]
```

`get` and `put` log when each entry was used (`DIR/used`). `build-cache gc` keeps the
entries used in the last `--pin-hours`. Then it adds the most recently used entries while
their blobs (each counted once) fit the budget, and stops at the first that does not. It
drops every entry whose deps were dropped, rewrites the index, and deletes the blobs of
the dropped entries that no kept entry names. A blob that no entry names (Mochi's
workspace files share the directory) is never touched. A deleted blob's space returns
when no workspace still clones or links it: `mochi workspace gc` removes idle
workspaces' outputs.

`toolchain gc` removes toolchains that no `lean-toolchain` under the roots names
(default `.`, four levels down: run it from the directory holding `ws/`), least recently
used first (the log `get`, `put` and `land` write, else the directory's age), until the
rest fit. A removed toolchain comes back with elan on next use. Mochi itself never
installs a toolchain: when `lean` would make elan download one (it is not installed),
`build-cache` treats the toolchain as unknown and uses no entry recorded with one.

## leanfacts and the statement check, per toolchain

`leanfacts` reads `.olean` files, which only the Lean that wrote them can read: the
v4.34.1 build of `leanfacts` fails on v4.35.0 outputs (`incompatible header`). The v4.35.0
build reads them (25,806 constants of Mochi's spec). So `MOCHI_LEANFACTS` may name a
directory of builds, one per toolchain:

```
tools/leanfacts_for.sh leanprover/lean4:v4.35.0      # ~/.cache/mochi/leanfacts/<githash>/leanfacts
export MOCHI_LEANFACTS=~/.cache/mochi/leanfacts
mochi toolchain leanfacts ws/<you>                    # which one `mochi land` will run
```

`mochi land` runs the build whose githash is the workspace's Lean (`pickFor`). If there
is none, the check does not run and says so; it never runs another Lean's `leanfacts`.
`LEAN_SYSROOT` is the workspace's own toolchain. A single binary in `MOCHI_LEANFACTS`
works as before.

## What is proved (`spec/Mochi/BuildCache/MultiProof.lean`)

Brute force first: `tools/multilean_check.py SEED N --mutants` checks every statement on
random inputs. It also checks that a broken variant of each definition is caught (no
toolchain in the steps, pins left out, any build picked, skip-and-continue instead of
stopping, no sort, pinned items not counted, sizes not added, no dep closure, duplicate
keys kept). Then the proofs, with no `sorry` and no axioms beyond Lean's:

- `put_toolchain`: every record `put` computes records its Lean.
- `get_toolchain`: for any index text, every file `get` writes comes from an entry each
  of whose recorded toolchains is the workspace's.
- `put_toolchain_sep`: after `put` from Lean `tc` (no key collision), none of its records
  is `Valid`, so none of its outputs is written, under Lean `tc' ≠ tc`.
- `pkgSteps_ins`, `pkgSteps_outs`, `get_pins`: a package entry records the toolchain, the
  platform and every pin. Its outputs stay under its package's prefix. `get` uses it only
  where they all agree.
- `pickFor_sound`: the `leanfacts` chosen was built for the workspace's Lean.
- `lru_perm`, `lru_pinned`, `lru_evicted_unpinned`, `lru_order`, `lru_budget`: the
  selection under a budget. Kept and evicted are the input. Pinned items are kept. No
  evicted item was used more recently than a kept unpinned one. The kept items' cost is
  within budget unless only pinned items are kept.
- `gc_sub`, `gc_ordered`: the collected index holds only first records of the old one
  and is `Ordered` (for any input), so C15a's `plan_good_iff` and `put_get` hold for it.
- `gc_covers`: every blob a kept entry names is kept, so `get` never plans a deleted blob.
- `gc_budget`: the kept blobs' sizes sum to at most the budget, unless every selected
  entry is pinned.
- `gc_lru`, `gc_evicted`: selection is least recently used first, and on an ordered index
  a selected entry is dropped only because one of its deps was.
- `gc_pinned`: on an ordered index whose pinned keys are closed under deps, every pinned
  key survives.
- `toolchainGc_inUse`, `toolchainGc_removed`, `toolchainGc_order`, `toolchainGc_budget`,
  `toolchainGc_perm`: a toolchain in use is never removed, the unused ones go least
  recently used first, and what stays fits the budget unless only the ones in use stay.

Trusted (`docs/TCB.md`, "Multi-Lean"): `lean --githash` names the toolchain. A package's
outputs are determined by the toolchain, the platform and the checked-out revisions. The
shell runs `lean`, `git` and `lake`, and deletes what the core says.

Tests: `tools/multilean_test.sh` covers the same tree under two Leans, a git dependency
(a fresh copy rebuilds nothing, another revision gets nothing), gc with a large and a
zero budget (and a blob no entry names surviving), toolchain gc on a fake `ELAN_HOME`,
and `toolchain leanfacts`. `tools/build_cache_test.sh` (C15a) still passes.

## Measured

See the table below (filled from `tools/multilean_measure.sh`).
