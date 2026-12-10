# Proof plan: mogi (M1 round 1, `spec/Mochi/Git/`)

Same rules as `proof-plan-lines.md`: no `sorry`, `axiom` or `native_decide`
when done; statements are not weakened silently.

**Status (2026-11-28).** Codec round trips and PutGet proved
(`Codec.lean`, `Lens.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`). `Hash.Sha1.sha1_spec` proved (`Hash/Sha1/Impl.lean`, a
byte-level reference in lean4-hash's style whose bridge to the spec needs
only `propext` and `Quot.sound`; `Hash/Sha1/Proof.lean`, the copied code
equals the reference). Its `Classical.choice` comes from the copied
upstream definitions themselves (bounds proofs in their `for` loops), not
from the proof.

**SHA-1 speed.** The copied SHA-1 ran at about 1 MB/s. Two `csimp`
theorems, lean-zip's technique, fix it without touching any definition or
proof. `Hash/Sha1/Lean/UIntFast.lean` gives upstream's `UInt32.rotateLeft`
(which computed through `BitVec.rotateLeft`) a two-shift body: 64 MB in
about 4.7 s instead of 57 s. `Hash/Sha1/FastCompress.lean` and
`FastHash.lean` run the 80 rounds as a tail-recursive loop over unboxed
`UInt32`s and register `hashWith_eq_fast : hashWith = hashWithFast`, proved by
reusing `Proof.lean`'s `compressBlock_abs`: about 2.3 s per 64 MB, roughly
28 MB/s, ahead of lean4-hash's SHA-256 (best of three on a loaded machine).
Upstream's block-wise streaming made no measurable difference either time,
so the byte fold stays. Two decoder fixes came out of the codec proofs, each with a
counterexample: `linesFieldsAux` rejects lines containing a newline, and
`Obj.decode` rejects sizes of `10^20` or more (so `decode_type` holds). The
theorems moved from `Import.lean` to `Lens.lean` unchanged; `Import.lean`
keeps the definitions. `put_get` also needed `resolve` to respect its fuel
(`resolve_all` gives `depthLt`), proved alongside `resolve_sound`.

## Hashes (`Hash/`)

Copied, not written (see `Hash/NOTICE`):

- **SHA-256**: lean4-hash (MIT). FIPS 180-4 bit-level spec, kernel-reducible
  reference, fast `ByteArray` implementation; `Hash.Sha256.sha256_spec` is
  proved upstream and re-checks here on v4.34.1 (axioms `propext`,
  `Quot.sound`).
- **SHA-1**: the implementation is lean-crypto-hash's (Apache-2.0). The spec
  `Hash/Sha1/Spec.lean` is ours, in lean4-hash's style, reusing its §3.1
  words, §5.1.1 padding and §5.2.1 parsing.

Statement to prove: `Hash.Sha1.sha1_spec : (sha1 msg).data.toList =
Spec.sha1_bytes msg.data.toList`.

## Codec (`Object.lean`, `Codec.lean`)

Objects (blob, tree, commit, tag) keep modes, names and header lines as raw
bytes, so the codec is lossless both ways: `decode_encode` (well-formed
objects decode from their encoding) and `encode_decode` (anything that
decodes re-encodes to the same bytes, hence the same hash). The same pair for
each layer: decimal sizes, tree bodies, header lines, header fields with
continuation lines, hex.

## Import and the lens (`Import.lean`)

- `resolve_sound`: with a `Verified` store (every object hashes to its key),
  a resolved tree encodes back to the hash it came from, its objects are
  exactly the store's bytes, and its directories are in git's order.
- `exportDir_toSnap`: the Mochi tree of a sorted node (one `mk` per entry,
  each op's past its ancestor directories) reads back, through
  `Tree.run … |>.live`, as the same node.
- `exportFast_eq`: the hash-map export that runs equals the export through
  the tree semantics.
- `put_get`, `put_get_commit`: PutGet. Export after import gives git's root
  tree hash and only objects that are byte-for-byte in git's store.

`Store.lean`: `verified_ofBatch` (proved) says the store built from whatever
the shell passes is `Verified`.

## Evidence (before the proofs)

- `tools/git_codec_check.py`: random messages vs hashlib (SHA-1, SHA-256);
  objects made by git in SHA-1 and SHA-256 repositories (trees from `mktree`
  with every mode and awkward names, commits with gpgsig/encoding headers,
  tags) through hash, decode, both round trips and `canonical`; the
  one-million-`a` vectors. 0 failures.
- `tools/mogi_repos.py`: `mogi import --check` over every repository in
  `~/Documents/code`; `--check` exports each imported tree and compares it
  with git's objects.
- `Hash/Vectors.lean`: the NIST example vectors as kernel-checked theorems
  on both specs.

## Sweep over `~/Documents/code` (2026-11-28)

`tools/mogi_repos.py --timeout 600` (HEAD of every repository,
`mogi import --check`, so every imported tree is exported and compared
with git's objects byte for byte):

| | |
| --- | --- |
| repositories with a `.git` | 184 |
| imported | 173 |
| commits imported and exported | 173 |
| export mismatches | 0 |
| trees refused (non-UTF-8 name, non-canonical) | 0 |
| skipped | 11, all repositories with no commits yet |
| timeouts | 0 |
| wall time | 1,235 s, on a machine at load average 15–28 |

Slowest: lean4-fix (253 s), VerifiedJS (132 s), gates-of-poseidon (83 s),
basis.ai (71 s). Before the SHA-1 speed-up, CoRE alone took 498 s; it now
takes 15 s.

Then the last 10 commits of each repository (`tools/mogi_repos.py -n 10
--timeout 300`, same `--check`):

| | |
| --- | --- |
| repositories imported | 169 |
| commits imported and exported | 1,383 (fewer than 10 in repositories with short histories) |
| export mismatches | 0 |
| trees refused | 0 |
| skipped | 11 with no commits, 4 over the 300 s cap (VerifiedJS, basis.ai, pldb-bingo, pldb-plwiki; each imports at HEAD in the first sweep) |
| wall time | 4,312 s |

Every commit that finished exported back to git's exact tree and objects.
The cap is the remaining limit on whole-history imports of the largest
repositories: `--check` re-hashes every blob of every commit's tree.

## Round 2: history into Mochi, GetPut, shared trees (2026-11-28)

**Status: proved.** No `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`.

- **History import (`History.lean`).** `mogi import --mochi [-n N | --history]
  GIT-DIR` records the commits along first parents, oldest first, as changes
  in the Mochi repository in the current directory: each commit's resolved
  tree is flattened to a workspace (paths and bytes) and recorded with
  m1-core's `Cli.doSnapshot`, exactly as `mochi snapshot` would. The author
  line becomes the change's agent, `git <hash>` its intent.
  - `importCommit_view`: on any store `mochi` could have built, importing a
    commit gives such a store again, and main checks out to exactly the
    files of a tree that encodes to the commit's tree with git's own objects
    (`CommitTree`). Composes `resolveMemo_sound`, `encode_decode` and
    m1-core's `built_snapshot`.
  - `importHistory_view`: the same for every commit of the import, at the
    point in the log where its change landed.
- **Shared trees (`Memo.lean`).** `resolveMemo` caches every resolved tree by
  hash with a depth bound, so a history import reads and decodes each
  distinct tree once. `resolveMemo_sound`: if every cache entry has what
  `resolve_sound` promises, so do the result and the new cache.
  `put_get_memo`: PutGet for the memoised import, which the report mode now
  uses.
- **GetPut (`GetPut.lean`).** `resolve_encodeNode` and `get_put`: exporting
  a Mochi tree made by the import and reading the objects back gives the
  same tree, for every tree git can store (`Node.Storable`: git's order,
  valid names, modes that match their content, sizes and hash lengths in
  range), assuming no two different objects of the export share a hash.

**Not carried over, by construction.** A Mochi workspace is paths and
bytes: file modes (executable, symlink) are dropped and gitlinks
(submodules) are left out. Only first parents are imported: a merge commit
is one change whose content is the merge result; side branches are not
replayed as changes. Both need m1-core changes (modes in the tree kind;
replaying a branch with `snapshot --on` and `merge`, then resolving).

**Not yet proved.** The final-store form of the history theorem, that after
the whole import `mochi show --at N` still gives commit N's files. It needs
two m1-core invariants: later landings leave an earlier change's snapshot
alone (`landC_snapAt` gives this for the store), and the line texts later
changes add never shadow earlier ones. The evidence below checks this form.

**Through the fast `mochi` (`HistoryFast.lean`, 2026-12-04).** After
m1-core's fast layer landed, `mochi` stores compact change objects and can no
longer read what the reference `Cli.doSnapshot` writes. `mogi import --mochi`
therefore records each commit as exactly the command `mochi snapshot` runs,
`Fast.run (.snapshot …)`, on the repository files (`importDisk`), and writes
the resulting files. `importDisk_twin`: if the starting files are the `Twin`
of reference files, then after each commit the fast files are the `Twin` of
the reference files after the same commands (so, by m1-core's
`twin_outputs`, every `mochi` command prints the same on both), and the
reference store there is one `mochi` could have built whose main checks out
to exactly the commit's files. Like `Twin`, it assumes the reference side
reports no hash collision (`RefOK`). ConZF's last 20 commits import in 17 s
(54 s through the reference path) and `mochi show` answers in 0.3 s.
`importHistory_view` stays as the reference-level theorem.

## Bounded memory: the windowed import (2026-12-04)

Loading every object of a history at once does not fit the large
repositories: the unpacked first-parent histories are guile-custom 2.2 GB,
flutter 6.7 GB, emacs 40.3 GB (`git cat-file --batch-check`), on a 24 GB
machine. `mogi import --mochi` now runs window by window (`--window K`,
default 256 commits):

- the shell asks git for the first-parent commit list (oldest first) and,
  per window, for the objects of exactly those commits' trees
  (`rev-list --objects --no-walk`), so memory is about one tree plus the
  window's changes;
- the core builds a verified store from each window's objects, checks that
  the window continues the first-parent chain (`chainB`, so the commit list
  from git is not trusted), imports it with `importMem` from the fast store
  it kept, and returns the next session.

`importWindow_twin`: each window leaves the files the `Twin` of the
reference files (`refAfter`), reloading to exactly the store the core keeps,
with `StepsOK` for every commit. `importMem_disk` now also proves the reload
(`Fast.FState.load` of the files after the actions is the in-memory store).
Evidence: 30 random repositories with 2-commit windows, every file at every
change equal to git (151 changes, 0 mismatches). wayland-reconnect (2,687
commits) imports at about 200 MB resident.

**Where the time goes now.** Sampling the import of wayland-reconnect: no
git-side function shows up (SHA, decoding, `resolveMemo`). The time is in
m1-core's fast snapshot (`Fast.FView.snapshot`), which per commit:

- flattens and re-diffs every file in the workspace (`fileLines` on every live
  file, `lineOps` on every kept file), changed or not: `lcsPairs`,
  `myersPairs`, `FL.liveOf`, the zombie checks and `splitLines` dominate the
  profile;
- flattens the tree from every tree op of the whole history
  (`TreeK.flatten ⟨tops⟩`), so each commit costs more as history grows;
- scans lists inside loops over the files (`wanted.contains`, `live.all`,
  `W.lookup`, `kept.any`), quadratic in the number of files.

So a commit costs about (files² + all lines in the tree + all tree ops in
history), whatever it changed. Fine for the median repository (37 commits),
hopeless for emacs (116k commits, thousands of files).

**Next performance task: an incremental fast snapshot (m1-core).** It has to
be inside `Fast.FView.snapshot`, because the fast `mochi` and its `Twin`
proof are about the exact `mochi snapshot` command: a cheaper change object
that merely checks out to the same files would break `Twin`. Three parts,
each proved to produce the identical `CObj`:

1. diff only the paths whose content changed: an unchanged file's
   `lineOps` contributes no ops (`diffLinesF` on equal line lists), so
   skipping it is the identity;
2. keep the tree's checkout incrementally instead of re-flattening the whole
   history's tree ops on every commit;
3. hash maps for the path lookups.

The changed paths must not come from trusting equal subtree hashes, which
would make the Mochi side depend on SHA-1 collision-freedom. Sound route:
carry the previous commit's resolved tree across windows (the union of two
verified stores is verified) and compute the changed paths from the resolved
trees. This is m1-core's fast layer and its twin proof, so it needs the
m1-core owner or an explicit hand-over.

## Incremental snapshot, stage 1: hash maps everywhere (2026-12-04)

Measured with `mogiprof` on synthetic repositories (one-line commits): with
250 files a commit took 0.2–0.35 s, with 1,000 files 2.2–3.3 s, quadratic in
the number of files. Sampling showed list scans, not line diffs: path
comparisons from `wanted.contains`, the all-pairs file-ancestor check in
`keep`, `pathOf` and `Tree.kindOf` lookups, and the tree flattening's
`eraseDups`, `aliveTargets'` and `distinctPlaces`.

Three `csimp` theorems replace those functions in compiled code with hash-map
versions proved equal to them, with no hypotheses, so `Twin`, `snapshot_lands`
and every other theorem hold unchanged:

- `TreeK.flatten_csimp` (`Fast/TreeFast.lean`): linear dedup, ops grouped by
  inode, `grow` over a hash set, distinct places in one pass;
- `FView.snapshot_csimp` (`Fast/SnapshotFast.lean`): the same traversals in
  the same order, with hash sets for `wanted`, the file ancestors and `kept`,
  hash maps for `pathOf`, kinds and workspace lookups, and the fast
  `wantedDirs`;
- `wfB_csimp`: distinct paths by linear dedup, proper prefixes by hash-set
  lookup.

With 1,000 files: `wfB` 5.4 s → 20 ms in total, the snapshot 17.7 s → 5.3 s,
a one-line commit about 0.5 s instead of 2.2–3.3 s. Checks: 20 random
repositories (96 changes) equal to git, `impl_check 1 30` 42,481 checks, 0
failures.

What remains per commit is linear in the tree: every live file is flattened
(`fileLines`) and every kept file re-diffed, changed or not (stage 2), and a
commit that adds many files is dominated by encoding, submit and land.

**Measured after stage 1 (machine at load average about 500; CPU times are
the reliable figure).** wayland-reconnect, last 300 commits (about 200 files,
2.4 MB tree): 207 s CPU in total, 760 MB peak. `FView.snapshot` 197 s (about
0.66 s a call; `doSnapshot` runs it again), workspace building 31 s, the
verified git store 6.5 s, git itself 0.7 s. The snapshot cost is now the
per-file work, `fileLines` (flattening each live file's whole line history)
and the diff of every kept file, so it grows with each file's history: the
full 2,687-commit history is roughly an hour.

**emacs needs more than the snapshot path.** Its HEAD tree is 5,645 files,
193 MB. A `Workspace` is `List (path × List UInt8)`, about 24–32 bytes of
memory per file byte, so one emacs workspace is about 5 GB, and the import
builds one per commit (116k commits). Stage 2 below removes the per-file
flattening and diffing, but emacs also needs m1-core's "bytes, not lists"
item (`plan-m1-core.md`, Next): workspace and line bytes as `ByteArray`, with
unchanged files shared between commits instead of rebuilt; and binary files
(PDFs, images) need an opaque kind instead of being split into lines
(basis-popl-flier: 1 commit, 20 files, 394 s and 4 GB).

**Stage 2 (next): cache flattened files across commits.** Keep, in the fast
store, each file key's flattened lines next to its line snapshot, updated
only where a landing changes the snapshot, so a snapshot flattens and diffs
only files whose line snapshot or workspace bytes changed. Proof: extend the
fast store invariant `FState.Inv` with "the cache is `FL.flatten` of the
snapshot it sits next to", show `land`/`submit` keep it (which needs the
fact that flattening a snapshot does not change when later changes extend
`Env`, since `hb` among existing ops is fixed), and show the cached
`fileLines` equals the uncached one under the invariant, so `sim_snapshot`
and `Twin` go through unchanged in statement.

## Stage 2a: skip the diff of unchanged files (2026-12-05)

`diffLinesF_same` (`Fast/DiffSame.lean`): when the new lines are the old
lines' texts, `diffLinesF` gives no ops, no texts and the same next id. The
fast snapshot skips the diff of such files (`BuildF.lineOpsF`), and
`snapshot_eq_snapshotF` still proves it equal to `FView.snapshot` with no
hypotheses. `lcsPairs` (untrusted) no longer calls `myersPairs` on an empty
middle, which returns `[]` there anyway; this was needed because
`myersPairs`'s `while` loops compile to opaque `partial` functions, so not
even its empty case can be proved. wayland-reconnect, last 60 commits:
byte-identical `.mochi` files, 18.6 s → 14.4 s CPU.

**What a commit costs now (sampled, wayland-reconnect).** About half the
samples are byte lists: converting every blob of every commit from
`ByteArray` to `List UInt8` (`entriesFiles`), `splitLines`, comparing line
lists, and allocating and freeing their cells. Flattening every live file
(`fileLines`) is about 10%; it grows with each file's whole line history, so
it matters more on long histories.

**emacs does not fit in memory with the current representation.** Lines and
workspace bytes are `List UInt8`, about 24 bytes of memory per byte of text.
The first emacs commit (5,645 files, 193 MB) needs about 4.6 GB for the
workspace alone, and the fast store keeps every line ever inserted the same
way in `FState.texts`, so the store for emacs's history (116k commits) would
need far more than this machine's 24 GB. A profiling run of 4 emacs commits
pushed swap past 19 GB and was stopped. Making emacs possible needs:

1. `FState.texts` as `ByteArray` (m1-core: the fast store and the checkpoint
   format), which bounds the store at about the size of the text;
2. the workspace as `ByteArray` in the fast snapshot path (mogi + snapshot
   path: a `doSnapshotB` over `List (path × ByteArray)`, proved equal to
   `doSnapshot` on the converted workspace, so no blob is converted unless
   its file changed);
3. the flatten cache (stage 2b), so a commit's cost follows what it changed.

## Stage 2b: the workspace as `ByteArray` (2026-12-05)

`Fast/SnapshotB.lean`: `doSnapshotB` takes the workspace as
`List (path × ByteArray)` and converts a file's bytes to a list only when the
file is new or changed. An unchanged file is recognised by `eqLinesB`
(`Fast/ByteLines.lean`), one pass over the `ByteArray`, proved to decide
`old = splitLines bytes.toList` (`eqLinesB_eq`). `doSnapshotB_eq`:
`doSnapshotB st W = doSnapshot st W.toW`, with no hypotheses. mogi builds
the workspace straight from the blobs' `ByteArray`s (`entriesFilesB`), and
`importMemB_eq` proves the new import equal to `importMem`, so
`importWindow_twin` is unchanged. wayland-reconnect, last 60 commits:
byte-identical `.mochi` files, 14.4 s → 7.0 s CPU (18.6 s before stage 2).

**emacs, first commit: still over 8 GB within 30 s.** The workspace is now
about 200 MB, but a first commit adds every line of the tree, and the fast
store keeps them as lists: the change object's texts (`CObj.texts`, shared
with `FState.texts`, about 4.6 GB for emacs's 193 MB tree) and the encoded
change object in the object store (`ObjStore`, a list of byte lists, another
4.6 GB or more). `ObjStore` is also searched linearly on each put, which is
quadratic over 116k changes. These are m1-core's types (the fast store, the
compact change object, the checkpoint codec that encodes them).

Measured scale: emacs's first-parent history adds 12.5M lines (deletes 7.5M),
about 5M live at HEAD. With text as `ByteArray` and a hash-map object store,
the text is about 0.5–1 GB and the line graph a few GB, so it would fit; with
C11 compaction dropping the 7.5M deleted lines, less.

## Full-history sweep: the 37 MISMATCHes (2026-12-08)

The full-history sweep on the Hetzner box (`tools/mogi_remote_sweep.py`,
183 repositories) reported 37 MISMATCH. The checker only said "file lists
differ"; it now prints `mochi show`'s exit code and stderr, the missing and
extra paths with their git modes, and the first differing byte of each
differing file (`tools/mogi_mochi_sweep.py`; the driver keeps these lines in
`~/mogi-sweep/details.txt`).

**One class: the store could not be read at all.** In every failing case
examined, `mochi show` aborted with "Stack overflow detected" (exit -6) and
printed nothing, so every path was "missing". It was not a mogi or spec bug:
the boot's fast path (`Crash.fastOK`) tests `valid co = co` on the whole
`.mochi/objects` file as `Bytes = List UInt8`, and core's
`DecidableEq (List α)` (`List.hasDecEq`) recurses once per byte without a
tail call. On the 1 GB thread stack this overflows at an `objects` file of
roughly 20 MB, which full-history imports of repositories with images or long
histories reach (langlib: 22 MB). The import itself was right: on the same
stores, the fixed `mochi` lists and prints every file.

**Fix (`Impl/ListEqTR.lean`).** `listEqTR` compares by a loop,
`listEqTR_iff` proves it decides equality, and two `@[csimp]` theorems
(`instDecidableEqList_eq_decEqTR`, `hasDecEq_eq_decEqTR`) make compiled code
use it; they are proved (decidability is a subsingleton), so the TCB is
unchanged. `importHistory_view`, `put_get` and `cli_t10` still depend only on
`propext`, `Classical.choice`, `Quot.sound`. Brute force before the proof:
all 1.19M pairs of `UInt8` lists over {0,1,255} of length ≤ 6 agree with
core's equality; a 60M-element comparison runs.

Evidence, old binary vs fixed binary on the same bundle:

| repository | commits | old | fixed |
| --- | --- | --- | --- |
| langlib | 206 | overflow, 1031 missing | ok, all 1031 files byte-identical (`mochi workspace new` vs `git archive`) |
| kirancodes.me | 41 | overflow, 135 missing | ok |
| vibemacs | 32 | overflow, 5608 missing | ok (5608 paths, 50 sampled files) |
| razzle (GitHub copy, 29 of 59 commits) | 29 | overflow, 2904 missing | ok |

Modes (executable, symlink) and gitlinks remain outside the model, as stated
under Round 2; the checker compares paths and bytes only, which is that
model (a symlink is compared as its target's bytes).

## C22: each change labelled by its commit (2026-12-10)

An imported change's agent was the whole `author` header (name, address, time) and its intent
`git <hash>`. `Mochi.Git.HistoryL` restates the windowed import with the label as a parameter
(`Label := Headed → Bytes → String × String`): `importDiskL`, `RefOKL`, `StepsOKL`, `refAfterL`,
`importMemL`, `importMemBL`, `importWindowL`, with `importDisk_twinL`, `importMem_diskL`,
`importMemB_eqL` and `importWindow_twinL` proved for every label the same way as the originals,
which are unchanged. `gitLabel` takes the author's name (the `author` header up to ` <`) as agent and
the message's first line as intent, `"git"` and `git <hash>` when missing; `mogi import --mochi` runs
`importWindowL gitLabel`. GetPut is untouched (`get_put` still proved).

The store no longer names each change's commit hash. Change N of a fresh import is the N-th commit
along first parents, so `tools/mogi_mochi_check.py` now matches them by position and also checks
each change's agent and intent against `git log --format=%an` and the subject. Evidence: the first
20 kitty commits give the same authors and subjects as `git log`; the check on a 3-commit repository
(one with an empty message) and 5 random ones: 27 changes, 0 mismatches. Stores imported before this
(Cove on the server) keep their old labels until they are imported again.

**C22-D (2026-12-10): the commit's short hash stays in the intent.** The lead's decision: a lookup
by hash should not depend on first-parent position. `gitLabelH` gives `<subject> (git <12-hex>)`,
and `git <hash>` when the commit has no subject; `mogi import --mochi` runs `importWindowL
gitLabelH` (the theorems are for any label, so nothing else changes). `tools/mogi_mochi_check.py`
expects that form: 27 changes, 0 mismatches.
