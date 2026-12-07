# Proof plan: crashes and system-call failures (Track 4, T10)

Same rules as `proof-plan-lines.md`. Code in `spec/Mochi/Crash/`, brute force in `tools/crash_check.py`.

**Status (2026-12-05): the ext4 + macOS model (Swap, below) is proved: `t10`, `t10_stable`, `recover_live`, `serve_live` for every platform. The shell still runs the Q7 protocol (`Mochi/Crash/`). Before that (2026-12-04): proved for `wal`, and every `mochi` command runs `wal` (Q7, below).** `t10`, `t10_stable`, `recover_live`, `serve_live` (`Main.lean`), and `cli_exec`, `cli_t10`, `cli_t10_stable`, `cli_recover_exec`, `cli_recover_disk` (`Cli.lean`). No `sorry`, `axiom` or `native_decide`. The shell that follows `walNext` and performs system calls is trusted (`docs/TCB.md`).

## Swap: ext4 and macOS (2026-12-05, proved)

The Q7 model assumed a failed `fsyncparent` never drops the parent's pending operations (motivated for ext4, not argued for macOS). This removes the assumption. The new model is `spec/Mochi/Swap/`, alongside the proved `Mochi/Crash/`, which still holds under its assumption.

**Model** (`Swap/FS.lean`, trusted):
- The parent directory holds store directories by name: `.mochi`, staging `.mochi-s<k>`, retired `.mochi-o<k>`.
- Parent operations: `mkdir`, `renamedir` (refuses an existing target, which needs `RENAME_NOREPLACE` / `RENAME_EXCL` in the shell), `rmdir` (refuses a non-empty directory), `list`.
- A failed `fsyncparent` persists a prefix of the pending parent operations. On `ext4` it keeps the rest pending; on `macos` it keeps or drops the rest, chosen afresh at each failure (dropped operations never become durable). The model takes the platform as a parameter, `Plat`.
- Trusted and not argued for APFS: the parent's operations persist in issue order (a prefix), after a failure and on power loss.
- A power loss keeps a prefix of the parent's, each store directory's and each file's pending operations.
- Durable renames act by name.

**Protocol** (`Swap/Wal.lean`). Serving is unchanged. Recovery no longer writes inside `.mochi`:
- It copies the source's valid frames into a fresh `s<n>`, `fsync`s both files, creates `complete` holding `n`, and `fsync`s `s<n>`.
- Then it renames `.mochi` to `o<n>`, renames `s<n>` to `.mochi`, and `fsync`s the parent.
- Only then does it remove `dirty` from `.mochi`, and every other `s<k>`/`o<k>`, removing `complete` first.
- The source is `.mochi`, else the highest `s<k>` holding `complete`, else the highest `o<k>`.
- `n` is one more than every index in the listing and than `.mochi`'s *generation*, the index in its `complete`.
- Nothing depends on a failed `fsyncparent` keeping anything: if it fails, the process stops and `dirty` stays in the new `.mochi`'s cache.

**Bug found and fixed: indices from the listing alone (variant `cache-index`) lose an acknowledged batch on macOS.**

`tools/crash_swap_replay.py` replays the execution:
1. A recovery's failed `fsyncparent` keeps `mkdir s2` and `mv .mochi o2` and drops `mv s2 .mochi`. Now `s2` is complete on disk but gone from the cache.
2. The next recovery and its cleanup leave a cache listing of just `.mochi`. Batch 1 is acknowledged.
3. The next recovery picks index 1 from the listing, and power is lost between its two renames.
4. On disk there is no `.mochi`, and the stale `s2` outranks the new `s1`.

That takes 4 crashes, 1 fault and 2 batches, beyond the exhaustive bounds. With the generation, the same prefix gives 0 violations over all 402 power-loss states; without it, 16 of 780 violate. On ext4 both versions pass.

Why the generation is enough: a name can be on disk but missing from the cache only after a dropped operation. The recovery that created that name passed its index into `.mochi`'s generation, which only grows along the cache's history. After a power loss, the cache is the disk, so the listing sees every name.

**Statements** (`Swap/Main.lean`): `t10`, `t10_stable`, `recover_live`, `serve_live`, with the statements of `Crash/Main.lean`, for every `p : Plat`.
- `recover_live` assumes the parent has finitely many entries, which every reachable state satisfies (`pfin_reach`).
- `recover_live` and `serve_live` say an execution exists; an execution may contain crashes and failed calls, so "without faults" is a property of the witnesses in `Swap/Live.lean`, not of the statements (as in `Crash/Main.lean`).
- All four are proved; `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.

**Proof** (`Swap/Proof/`), by `crash_adequacy` as before, with the invariant `Good`:
- *Views* (`View.lean`): what a boot after some crash can see. That is the cache (a kill), or a power-loss outcome: a parent prefix, each directory's prefix, and each file's persisted state. Each kind of step either narrows the views or adds an old view with the new operation applied.
- *Reports* (`Rep.lean`): a boot's source in a view (`Cand`): `.mochi`, else the highest complete `s<k>`, else the highest `o<k>`, else nothing. What it reports is the frames of that source (`Rep`). `ObsEq` says two views report the same.
- *Invariant*:
  - `CrashOKP`: every view reports what the ghost state allows, above the floor. The ghost state is the list of issued batches, each with whether it was acknowledged and whether its objects are durable; the floor is what the last recovery reported (both as in `Crash/Proof/`, see "Proof (as done)" below).
  - `Bnd`: fresh ids, and in every view the parent and each directory are injective.
  - `GenInv`: every staging index in any view is at most a cached index or the generation. This is what makes `fresh l g` exceed every staging index in every view, which is the bug the generation fixes.
  - `CleanInv`: for the fast path, a marker-free, valid cached store is settled: it is the same directory and inodes in every view, exact.
  - `CtlInv`, per state:
    - `Stage` while building `s<n>`: only `s<n>` names the new directory, every other staging index in any view is below `n`, and its inodes are fresh.
    - `Staged` once it is synced.
    - `Done` after the swap's `fsyncparent`: `.mochi` is the new directory in every view. This alone gives `CrashOKP`, `GenInv` and `CleanInv`, so the cleanup only needs `Bnd`.
    - The serve states, which are the old ones, for `.mochi`'s two inodes.
- About 4,400 lines (with the model) across `View`, `Rep`, `Steps`, `Inv`, `Glob`, `Ctl`, `Boot`, `Stage`, `Swap`, `Serve` and `Main`.

**Why the `o<k>` fallback.** It is never needed for safety: variant `refuse-old` stops there instead and passes every bound. It is there so that `recover_live` holds from *any* state, as in `Crash/Main.lean`, rather than only from reachable ones.

**Evidence** (`tools/crash_swap_check.py PLATFORM crashes faults batches VARIANT`):
- It checks T10, stability, and that the files hold exactly the report.
- It also checks liveness: a process in which no call failed must reach its report.
- Restarts are capped, and every cut is counted (`cut`). A cut run always contains a stuck process, so the liveness check catches it.
- Deterministic errors (`eexist`, `enotempty`, `enoent`) cost no fault.

| platform | variant | crashes / faults / batches | executions | violations |
|---|---|---|---|---|
| both | `good` | 1 / 1 / 1 | 44,805 (macos), 42,525 (ext4) | 0 |
| both | `good` | 0 / 3 / 1 | 146,584 / 115,495 | 0 |
| both | `good` | 0 / 2 / 2 | 9,876 / 9,004 | 0 |
| both | `refuse-old`, `lowest-staging`, `no-complete` | 1/1/1; macos also 0/3/1, 0/2/2 | as `good` | 0 |
| both | `fixed-names` | 1 / 1 / 1 | 35,700 / 33,913 | 7,377 / 7,055 (livelock, 2,101 / 2,037 cut) |
| both | `early-cleanup` | 1 / 1 / 1 | 30,046 / 28,254 | 100 |
| macos | `cache-index` | replay (4 / 1 / 2) | 780 power-loss states | 16 |
| ext4 | `cache-index` | replay (4 / 1 / 2) | 736 power-loss states | 0 |
| both | `good` | replay (4 / 1 / 2) | 402 power-loss states | 0 |

macOS rows use the current model (keep or drop per failed `fsyncparent`).

The 1/2/1 and 2/1/1 runs on the fixed design are in progress (started 2026-12-05 with macOS always dropping; macOS now keeps or drops per failure, and with one fault that is exactly the union of the `macos`-drop and `ext4` runs).

Random walks on the fixed design (`random ITERS SEED`, macOS, always dropping) reach both elements the small exhaustive bounds miss:

| variant | crashes / faults / batches | runs | violations |
|---|---|---|---|
| `no-complete` | 4 / 2 / 2 | 5,000 | 5 |
| `lowest-staging` | 4 / 2 / 2 | 5,000 | 1 |
| `early-cleanup` | 4 / 2 / 2 | 5,000 | 33 |
| `fixed-names` | 4 / 2 / 2 | 5,000 | 635 |
| `cache-index` | 6 / 2 / 2 | 200,000 | 0 (only the directed replay reaches it) |
| `good` | 6 / 3 / 3 | 400,000 per platform | 0 |



Before the fix, the old checker gave these results:
- `no-complete` violated at 2/1/1 (1,992 violations).
- `good` gave 0 at 2/1/1 on both platforms.

That checker had three weaknesses, found by the failure-mode review:
- Deterministic errors cost a fault.
- The restart cap hid livelock silently.
- A failed read of `complete` fell through to the next candidate.

All three are fixed.

The review also found that a protocol which retries `fsyncparent` once and carries on passes on `ext4` but fails on `macos` (24 violations at 1/1/1). So the drop rule is exercised.

`lowest-staging` (pick the lowest complete `s<k>`) passes at every small exhaustive bound; the random walk above breaks it. The scenario it needs, 1 fault and 2 crashes:
1. A failed swap leaves a complete `s<j>`.
2. A good swap acks a batch, then a power loss reverts the unsynced removal of `s<j>`.
3. The next swap is interrupted between its renames, leaving a stale `s<j>` and a fresh `s<m>`.

The 2/1/1 run is in progress.

## Q7: the whole CLI (2026-12-04)

Every `mochi` command is now one process of `wal`, so T10 and stability cover everything the CLI reports. The shell prints a command's output only after `wal` acknowledges its batch; that ordering is shell logic (`runProc`, trusted), not a theorem, since `Run`/`CliTrace` do not model messages.

**Protocol.**

- *Boot.* Read `objects`, `log` and the marker `dirty`.
  - **Fast path:** the marker is absent and both files exist with no torn tail. Report the files, with no writes and no `fsync`.
  - **Slow path:** otherwise, `mkdir .mochi` (`eexist` is fine), create the marker, `fsync` the parent directory, recover as before, remove the marker, report.
- *Serve* (one batch per process). Create the marker, then append and `fsync` objects, then append and `fsync` records, then acknowledge, then remove the marker. If repair fails, the marker stays in place.

The marker is present whenever the store may be unclean: the cache ahead of the disk, or a rename pending. Creating it needs no `fsync`. Only a kill leaves an unclean store behind, and a kill keeps the page cache. After a power loss the cache is the disk, so the store is clean except for a torn tail, which the fast path checks for.

**Model additions** (`FS.lean`):

- `unlink`.
- The store directory in its parent: whether it exists durably, exists in the cache, or has a pending `mkdir`. `mkdir` and `fsyncparent` act on it.
- A power loss may lose a store directory whose `mkdir` isn't durable, together with everything in it.

**Assumption, for the lead to confirm.** A failed `fsyncparent` persists the `mkdir` or leaves it pending, to be retried by the next `fsyncparent`. It does not drop it, unlike `fsyncdir`. The motivation (unchecked, from memory, not from a source): on ext4 a failed metadata write aborts the journal, so no later `fsync` succeeds and the "dropped but later reported durable" case cannot arise. Nothing here covers macOS/APFS, which the shell targets (`F_FULLFSYNC`); there the assumption is simply trusted. With "drop" semantics no `fsync` can ever make `.mochi` durable again after such a failure, and handling that needs `.mochi` to be recreated in a fresh directory. `tools/crash_cli_check.py drop-parent` shows the failure: `fsyncparent` fails, the next process retries it with nothing pending, and a power loss loses the store.

**Invariant additions** (`Proof/Inv.lean`):

- `Quiet`: pending directory operations touch only the marker. This replaces "nothing pending".
- `Root`: the store directory is empty until it exists; it exists after `mkdir`; it is durable after `fsyncparent` succeeds.
- `DirtyInv`: with no marker, and both files present and valid, the store is clean (the directory is durable, `Quiet` holds, and both files are durable and exact).
- `Readable` gains "the store directory may be lost" when it isn't durable.

**Theorems** (`Cli.lean`):

- `Run` is one process and `CliTrace` is processes one after another, each followed by a kill or a power loss.
- `cli_exec`: every CLI trace is an execution of `wal`.
- `cli_t10`, `cli_t10_stable`: T10 and stability for the CLI, starting from a directory with no store.
- `cli_recover_exec`, `cli_recover_disk` now start at `wal.boot`, the shell's entry point, which used to be `.readO`. `cli_recover_disk` also needs `Root fs .bootO`: the store directory is empty if it doesn't exist, and durable or being created if it does. Real directories satisfy this.
- `batchOf_frames`: the batch the core builds appends exactly the command's bytes.

`t10`, `t10_stable`, `recover_live` and `serve_live` keep their statements, now about the extended `wal`.

**Evidence.** `tools/crash_cli_check.py`, one batch per process, checking T10, stability and that the files hold exactly what was reported:

- `good` passes, and the fast path is taken (the run counts fast-path reports);
- the variants `no-marker`, `late-marker`, `no-serve-marker`, `no-parent-sync` and `drop-parent` each fail;
- the counts are in the Q7 evidence table below.

The checker explores every error result Lean's `Step.fail` allows, and after the last batch it boots one more process (counted as a crash), so a kill after the last change is covered. The first version did neither: it could not detect a missing serve marker (found by the failure-mode check, fixed before these numbers).

`tools/cli_recover_test.sh` runs the real binary:

- recovery after a torn tail, from both `recover` and an ordinary command;
- a leftover marker;
- `init` keeping an existing store;
- a missing store refused, except by `init` and `recover`.

**Q7 evidence table** (`tools/crash_cli_check.py`, regenerated after the fixes):

| variant | crashes | faults | batches | executions | fast-path reports | violations |
|---|---|---|---|---|---|---|
| `good` | 1 | 1 | 2 | 52,638 | 24,578 | 0 |
| `good` | 1 | 2 | 1 | 918,691 | 318,926 | 0 |
| `no-marker` | 1 | 1 | 2 | 40,403 | 19,024 | 1,158 |
| `late-marker` | 1 | 1 | 2 | 53,986 | 25,119 | 30 |
| `no-serve-marker` | 1 | 1 | 2 | 41,938 | 22,784 | 0 |
| `no-serve-marker` | 1 | 2 | 1 | 842,590 | 327,515 | 14 |
| `no-parent-sync` | 1 | 1 | 2 | 57,030 | 26,390 | 1,640 |
| `drop-parent` | 1 | 1 | 2 | 52,287 | 24,382 | 21 |

The serve marker matters only after an `fsync` failure followed by a failed repair, so it needs 2 faults to show.

**Shell changes** (`docs/TCB.md`):

- `runProc` follows `walNext`.
- The command's batch is built by `batchOf` from `Fast.run`'s actions.
- `init` no longer empties an existing store.
- Commands other than `init`/`recover` refuse a directory with no `.mochi`.

**Found while testing (pre-existing, not Q7):** `mochi log` on a store written by `mogi import --mochi` fails with "missing or undecodable object". The pre-Q7 binary fails the same way. So `tools/mogi_mochi_check.py` fails on `main` too.

## Model (`FS.lean`, trusted)

One directory of files, Ferrite-style:

- each file has durable bytes, cached bytes (what reads see) and the operations since its last `fsync`;
- the directory has durable entries, cached entries and pending creates and renames.

Every system call can fail:

- `read`, `create`, `rename`, `write`, `append`, `trunc` fail with no effect, and a write can be short;
- a failed `fsync` persists *some* prefix of the pending operations, the last possibly torn, and drops the rest. The cache keeps the new bytes, and a later `fsync` reports success without writing them. This is Linux after `EIO` ("fsyncgate"). A failed `fsyncdir` is the same for directory operations.

A crash (`Crash`) is either a kill, where nothing changes and the page cache survives, or a power loss. A power loss keeps a prefix of each file's pending operations (the last possibly torn) and a prefix of the directory's, and the cache becomes the durable state.

Assumptions, as in Ferrite's ext4 `data=ordered` model and FSCQ:

- operations on one file persist in order;
- operations on the directory persist in order;
- a torn write persists a prefix of its bytes;
- a truncate is atomic;
- nothing orders different files, or a file against the directory.

Perennial's `crashfs` is the toy at the other end: whole-file writes that are atomic and immediately durable, nothing fails, and a crash changes nothing.

## Executions (`Node.lean`, trusted)

The structure of Perennial's `RealCrashNsteps`. A node runs its boot program; a crash restarts the boot program from any state `Crash` allows, any number of times, including during recovery. A program is a control-state machine that makes calls, receives input, emits observations or stops.

`crash_adequacy` is the proof rule: an invariant of (control state, file system, observations so far) preserved by every call outcome, input, emission and crash holds throughout.

## The store protocol (`Wal.lean`)

Boot program: recover, then serve.

- **Recover.**
  1. Read `objects` and `log`, creating a missing one.
  2. For each file, copy its valid frames to `f.tmp`, `fsync` it, and `rename` it over `f`.
  3. `fsync` the directory.
  4. Emit `recovered`.
- **Serve.** For each batch:
  1. Append its objects, then `fsync`.
  2. Append its records, then `fsync`.
  3. Emit `ack`.

  On a failed append or `fsync`, truncate that file to its last durable length and `fsync` it. If that fails, stop.

**T10** (`t10`): at every `recovered objs recs`, `Allowed (issued pre) objs recs`:

- over the issued batches in order, the recovered objects are `take q_i` of each batch's objects and the records `take p_i`;
- acknowledged batches are whole;
- `p_i > 0` implies `q_i` is whole, so no record lacks its object.

`recover_live` and `serve_live` rule out a vacuous protocol: with no faults, recovery finishes and batches are acknowledged. As stated they do not compose on their own: `recover_live` says nothing about the directory afterwards, and `serve_live` needs both files cached. The composition goes through `copy_live` (`Main.lean`).

## Evidence

`tools/crash_check.py` enumerates every execution of the protocol on 2–3 small batches, with a bounded number of crashes (kill or power loss, at every point, every persisted prefix and tear) and faults (every failure outcome). Results for `good`, the protocol in `Wal.lean`:

| crashes | faults | batches | executions | violations |
|---|---|---|---|---|
| 1 | 2 | 2 | 78,851 | 0 |
| 2 | 1 | 2 | 534,020 | 0 |
| 2 | 1 | 3 | 1,110,820 | 0 |
| 1 | 1 | 3 | 10,756 | 0 |
| 3 | 1 | 2 | 41,548,223 | 0 |
| 2 | 2 | 2 | 7,465,176 | 0 |
| 1 | 3 | 2 | 357,343 | 0 |

Each row is one run with exactly those bounds; no single run combines 2 crashes with 2 faults, or 2 faults with 3 batches.

`STABLE=1` also checks that each recovery extends the previous one (see "Gap" below): 0 violations at 1/2/2 (78,851 executions) and 2/1/2 (534,020).

Every simpler protocol violates T10 (2 crashes, 1 fault, 2 batches; regenerated 2026-12-03 from the committed tool):

| variant | what it drops | violations |
|---|---|---|
| `shell` | today's `mochi`: no `fsync`; `recover` rewrites in place | 114,382 |
| `truncate-recover` | `shell` plus an `fsync` after the rewrite | 24,329 |
| `fsync-order` | log made durable before objects | 66,144 |
| `no-repair` | keeps serving after a failed append | 8,306 |
| `inplace` | recovery rewrites in place and `fsync`s the directory, no rename | 13 |
| `no-rewrite` | `inplace` without the rewrite | 51 |
| `no-dirsync` | no directory `fsync` at the end of recovery | 86,632 |

Two of these were found while designing the protocol, as counterexamples to earlier versions of `good`:

- **Kill after an unsynced create.** The name is in the cache but not durable. Recovery sees the file, so it must `fsync` the directory unconditionally.
- **Failed `fsyncdir`.** The pending creates are dropped, and a later `fsyncdir` succeeds with nothing to persist. Recovery cannot tell from the cache which names are durable. So every recovery must put a fresh rename in flight, hence copy and rename rather than rewrite in place.

## Gap (closed by `t10_stable`): successive recoveries are not required to agree

`Allowed` relates each recovery only to the batches issued before it, not to earlier recoveries. So T10 alone permits this:

1. A recovery returns an unacknowledged batch `b₁`, say its `submit` record.
2. A client builds an acknowledged batch `b₂` on it, say a `land` of that change.
3. A later recovery drops `b₁` and keeps `b₂`: a `land` without its `submit`.

The protocol does not do this. After a successful recovery, both files are durable and exactly what it returned, and repair never truncates below that. The brute force agrees: `STABLE=1`, 0 violations. But no theorem says it yet.

`t10_stable` (approved by the lead 2026-12-04, proved): each recovery's objects and records extend every earlier recovery's. The invariant carries a *floor*, what the last recovery returned:

- every content a recovery could read extends the floor;
- recovery reads above the floor;
- the `recovered` emission raises the floor.

## Consequences for `mochi`

- **Fixed (2026-12-04):** `mochi recover` used to rewrite each file with `write`, which is truncate-then-write, so a power loss in between could lose every record (`truncate-recover`).
- **Fixed (Q7, 2026-12-04):** every command runs `wal` (`runProc` in `spec/Main.lean` follows `walNext`; system calls by `sys`; a C shim for `fsync` (`F_FULLFSYNC` on macOS) and `truncate`; all trusted, `docs/TCB.md`). Recovery runs only when the marker or a torn tail says so, so a clean command costs no copy. End-to-end test: `tools/cli_recover_test.sh`.

## Proof (as done)

`crash_adequacy` with `T10Inv c fs h`:

- some ghost state `G` projects to `issued h` and satisfies `Good G fs c`;
- every recovery in `h` returned an `Allowed` result.

`Good G fs c` (`Proof/Inv.lean`) has three parts.

- **`CrashOK`.** Every content a recovery after a crash could read (`Readable`) is allowed: `OOK G` for `objects`, `ROK G` for `log`. These are the per-file halves of `Allowed`. A ghost flag per batch says whether its objects are durable, which decouples the two files, and `allowed_of` puts them back together. A crash, `fsync` (ok or failed) and `fsyncdir` (ok or failed) only narrow `Readable`. So most steps keep `CrashOK` for free (`readable_crash`, `readable_sync`, `readable_syncdir`).
- **`GS`** (`Proof/World.lean`), the directory invariant, in every *world* (the cache, or the durable directory plus any prefix of the pending operations):
  - the four names map to distinct inodes below `next`;
  - a cached `f.tmp` inode is under no other name in any world;
  - a cached `f.tmp` name survives a successful `fsyncdir`.
- **`CtlInv`**, per control state.
  - During recovery: the read contents are allowed, and the temporary file's bytes are tracked through truncate, write and `fsync`. After the rename, `Done` holds: cached and `fsyncdir`-durable, exactly the valid frames.
  - During serving: the directory has nothing pending, and each file is durable and exactly its frames, with lengths `lo`/`ll`. While a batch is in flight, the file being appended or repaired is described by its bytes and pending operations.

The ghost state changes at `begin` (new batch), at a successful objects `fsync` (objects durable) and at `ack`.

Files:

- `Proof/Basic.lean`: bytes, `Persist`, step inversion.
- `Proof/Frames.lean`: `readLog_take` (whole frames, then any prefix of more frames, read as the whole frames and a prefix of the rest), `OOK`/`ROK`, `allowed_of`.
- `Proof/World.lean`, `Proof/Inv.lean`: worlds, `Readable`, `GS`; create, rename and `fsyncdir`.
- `Proof/Recover.lean`, `Proof/Serve.lean`: one lemma per control state.
- `Main.lean`: dispatch, `t10`, liveness.

## Proof plan (as written before the proof)

Use `crash_adequacy` with an invariant `∃ D, CrashOK D ∧ CtlInv D c`, where `D` is a ghost set of batches whose objects are durable.

- `CrashOK`: every content a later recovery could read for `objects` satisfies the following, over every directory world (a prefix of the pending directory operations, with a persisted prefix of each file's pending operations) and the cache:
  - its frames are `concat take q_i objs_i`, with `q_i` whole if `i` is acked or in `D`.

  Every content for `log` satisfies:
  - its frames are `concat take p_i recs_i`, with `p_i` whole if acked;
  - `p_i > 0 → i ∈ D`.

  `fsync` and `fsyncdir` only shrink the set of contents, whether they succeed or fail. So they preserve `CrashOK`.
- Global structure, holding in every world and in the cache:
  - the four names map to distinct inodes below `next`;
  - a cached `f.tmp` name is in the "fsyncdir-would-persist" directory;
  - a name missing from the cache is missing there too.
- Per control state: recovery tracks the temp file's contents and the read values; serving tracks that the directory is durable and each file is exactly its frames, of length `lo`/`ll`, with nothing pending.

## The head checkpoint (`Ckpt.lean`)

`ckNode` writes `head` by create-or-truncate `head.tmp`, a full write, `fsync`, `rename` over `head` and `fsyncdir`, and stops on any failure. Its theorems are `ckpt_atomic` (a read of `head`, now or after one more crash, sees its initial contents or one begun string, in full) and `ckpt_live`.

**Brute force** (`tools/crash_check.py ckpt CRASHES FAULTS WRITES`). The writes are `(1,2)`, `(3,)` and `(4,5,6)`. Each run covers three clean initial states: no `head`; `head` only; `head` with a stale `head.tmp`. At every point it checks the read of `head` now and after every power loss (every persisted prefix of the directory and file operations, with every tear).

| crashes | faults | writes | executions | points checked | violations |
|---|---|---|---|---|---|
| 1 | 1 | 2 | 1,041 | 2,301 | 0 |
| 2 | 1 | 2 | 9,470 | 15,719 | 0 |
| 1 | 2 | 2 | 1,811 | 3,071 | 0 |
| 2 | 2 | 3 | 111,380 | 177,057 | 0 |
| 3 | 1 | 3 | 449,762 | 765,093 | 0 |
| 1 | 3 | 3 | 5,725 | 9,051 | 0 |
| 3 | 2 | 3 | 1,023,449 | 1,443,560 | 0 |
| 4 | 1 | 2 | 205,579 | 269,070 | 0 |

The check catches broken protocols. At 2 crashes, 1 fault and 2 writes, `ckpt-nosync` (no `fsync` before the rename) has 8,987 violating points, and `ckpt-inplace` (truncate and write `head` itself) has 4,454.

**`ckpt_atomic` is false as stated.** `Clean` does not say that `next` is a fresh inode, or that `head.tmp` and `head` are different inodes. Take `head ↦ 0` with `next = 0`. The first `create head.tmp` allocates inode 0 again and empties it, so `head` reads `[]`, which is neither its initial contents nor the begun string. A `head.tmp` hard-linked to `head` fails the same way through the truncate. Both are proved in Lean as `ckpt_atomic_false` (`Proof/Ckpt.lean`), and `crash_check.py ckpt-badinit` reports them: at 1 crash, 1 fault and 2 writes, 442 violating points, all from the two bad initial states.

**Smallest fix:** add the hypothesis `CkWF fs₀`, which says every cached name's inode is below `next` and `head.tmp` does not name `head`'s inode. Every state the WAL protocol reaches satisfies the first part (`GS.bnd`).

**Proved:**

- `ckpt_atomic_wf` (`Proof/Ckpt.lean`): `ckpt_atomic` with the extra hypothesis `CkWF fs₀`.
- `ckpt_live` (`Ckpt.lean`), as stated. Because `fs` is arbitrary, its cache and pending directory operations need not agree with its durable directory, and then a crash-free write need not leave `head` durable. So the execution first takes a power loss that persists nothing, which makes the cache the durable state. From there the write needs no crash or fault.

The proof of `ckpt_atomic_wf` uses `crash_adequacy` with `CkInv`, built on the worlds of `Proof/World.lean`:

- In every world, inodes are below `next`, and `head.tmp` and `head` name different inodes.
- The cached `head.tmp` inode is under `head` in no world.
- A successful `fsyncdir` would keep the cached `head.tmp` inode under `head.tmp`.
- `head`'s content now, and every content a crash could leave in any world, is the initial one or a begun string.
- Per control state, the proof tracks the bytes of the `head.tmp` inode through truncate, write and `fsync`. At the rename that inode is durable and holds the bytes. At the `fsyncdir`, the cache has no `head.tmp`.

`ckpt_atomic` itself still has its `sorry`. It cannot import `Proof/Ckpt.lean`, which imports `Ckpt.lean`. The lead has to choose: move the statement next to its proof with the `CkWF` hypothesis, or strengthen `Clean`.
