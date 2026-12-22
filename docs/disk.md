# Disk for parallel fleets

Every agent workspace used to be a full copy of the repository plus its own Lean build
output (hundreds of MB to several GB), and nothing removed stale ones. Four pieces fix
that.

## 1. Workspaces from a per-machine object cache

Each machine has one content-addressed cache, `~/.cache/mochi/cas` (`MOCHI_CACHE` to
move it). `blobs/HH/HASH` holds bytes by SHA-256, in the build cache's layout, so the
same directory is also a local build cache (`index`).

When `mochi` writes a workspace file of 8 KB or more (`workspace new`, `refresh`), the
shell (`Cas.materialize`) places it by a copy-on-write clone of the blob for those
bytes: `clonefile` on APFS, `FICLONE` on btrfs and XFS. Ten workspaces of the same 4 MB
file take no extra space on APFS (`tools/disk_test.sh` measures it). Editing one
workspace's file changes no other workspace and not the cache. Where the file system
cannot clone (ext4), the file is written as before. Smaller files and the store's own
files (`.mochi/`) are always written. `MOCHI_CAS=0` turns cloning off.

**What stays true, however files are placed.** The proved core decides every byte a
workspace gets; the shell only chooses how to put those bytes on disk. A blob is used
only after its bytes are compared with the bytes wanted. A damaged blob is replaced, not
used. A blob is written once, through a rename, and made read-only, and a clone is a
snapshot of it. So a workspace's files equal its base snapshot plus its edits.
`tools/disk_test.sh` checks this file by file against `mochi show --at BASE` for cloned
workspaces, for workspaces made with cloning off, and for the no-clone fallback. It also
checks after edits, after a landing and a `refresh`, and after a blob is damaged.

## 2. Build outputs through the same cache

`mochi build-cache get` (C15a) now also reads the machine's cache. Its index is added
to the source's: the plan is sound for any index text (`get_sound`). Blobs come from
the machine's cache first, and fetched blobs are kept there. Each output is placed by a
clone of its checked blob (its SHA-256 is checked before placing). On a file system that
cannot clone, `.olean` and `.ilean` files are hard links to the read-only blob. That is
safe because Lean unlinks those before writing them (tested: a rebuild over linked
outputs succeeds and leaves the blob as it was). Every other output, which Lake rewrites
in place (`.trace`, `.hash`), is copied.

`mochi build-cache put` adds outputs to a cache by cloning them, not copying. Without
`--dir` it adds them to the machine's cache, so the next workspace's `get` places them
by clone:

```
cd ws/<you>/spec
mochi build-cache get        # the machine's cache, then the server's
lake build
mochi build-cache put        # share this build with the machine's other workspaces
```

## 3. `mochi workspace gc` and the server's stale list

`mochi workspace status WS [--json]` (proved, prints only: `statusActs_all`) compares a
workspace's files with its base change's. It lists the paths changed, added and removed.
`clean` means everything in the workspace is on `main`.

`mochi workspace rm NAME [--discard-unlanded] [--json] [--remote URL]` uses
that same status check before dispatching removal. By default it refuses with
exit 1 and lists changed, added and removed paths, preserving the workspace and
not recording `workspace_rm`. An unreadable or conflicted base also refuses.
Land the edits first, or explicitly pass `--discard-unlanded` to delete them.
Clean workspaces need no flag; `.mochi` metadata is excluded from the comparison.

Run `mochi workspace gc [--idle DAYS] [--grace HOURS] [--status-timeout SECONDS]
[--discard-unlanded] [--dry-run] [--remote URL]` from the directory holding `ws/`.
Use `--dry-run` to preview decisions without deleting anything.

| status | not used for | gc |
|---|---|---|
| clean (all of it on `main`) | `--grace` hours (default 1) | removes it, with `mochi workspace rm`, which records `workspace_rm` |
| edits not on `main` | `--idle` days (default 7) | removes its build outputs (`.lake`, derived data) and keeps its sources |
| edits not on `main` | `--idle` days, with `--discard-unlanded` | removes it |
| status cannot be read (no store, an older server) | any | keeps it |

Age starts at the newest modification time in the workspace, including the root
directory, `.mochi` and build outputs. GC stops scanning and skips status as soon
as it finds a timestamp younger than **both** thresholds. Either threshold can
be zero. At a threshold, status still decides. Future timestamps, unreadable
age metadata and symlinked workspace roots cause GC to keep the workspace.
GC does not follow directory symlinks to find build outputs.

`--status-timeout` takes a positive whole number of seconds (default 30). Each
remote status check shares one budget across project lookup, basis lookup,
compact status and full fallback. A clean candidate still goes through guarded
`workspace rm`, whose independent status check gets a fresh budget. GC keeps
a workspace on failed or expired status, even with `--discard-unlanded`.
Failed removals contribute zero bytes to the total.

The deadline limits curl transfers. It starts on entry to remote status and
each transfer gets the time left. Local scans, encoding, decoding, subprocess
startup and store locks can still run past it. GC processes workspaces in
sequence. There is no deadline on a mutation, a whole child or the sweep.

Before status, GC records the identities of the workspace, metadata directory,
base marker and build directories, plus each entry's relative path, type, size
and modification time. GC keeps status hints in memory. After sizing it takes
a nonblocking exclusive lock on the existing base marker and checks the sample
again. This applies to dry runs and explicit discard too. The GC child checks
again before sending a removal request.

Immediately before a removal, GC rechecks the identity of the workspace or
build directory. A replacement detected at this point stays at its own path.
There is still a race between the identity check and the rename. GC handles
a change during that interval by preserving the moved tree for recovery.

GC atomically renames each target into a private sibling
directory before the final scan. It compares the moved tree with the earlier
sample, allowing for the change of path and the rename's effect on inode change
times. It deletes only the moved tree, and only if the sample matches and the
original name is still absent. Ordinary `workspace rm` is unchanged.

If the comparison fails or a writer reuses the name, GC prints `preserved at`
and the recovery path. It leaves both trees alone. Look beside the original
target for `.mochi-gc-*/tree` (workspace) or `.mochi-gc-*/.lake` (build), including
after an interrupted sweep. Inspect these before restoring anything. GC skips
workspaces containing a pending recovery directory. A server may already have
recorded removal when the final check fails.

The lock coordinates GC runs. A writer with an open file or working directory
inside the moved tree can still write after the scan passes that file. Stop
such writers before GC. Changes preserving all sampled metadata can go undetected.

A completed sweep returns 0 even if it skipped workspaces. Invalid options
return 2. After building `mochi`, run `python3 tools/workspace_gc_test.py`
from the repository root. It exercises dry runs, real removals and concurrent
writers in disposable local stores with a loopback server.

`mochi workspace list [--idle DAYS] [--json]` reads a store's event log
(`Agent/Workspaces.lean`). A workspace appears at `workspace_new` and disappears at
`workspace_rm`. Every other event naming it moves its last use. A workspace is stale
after `--idle` days (default 7) without use. On the server the log holds every remote
workspace. The forge site publishes the list after every landing as
`/<project>/workspaces.json`, without the events themselves, which name read sets.
`mochi workspace list --remote URL` reads that file and judges staleness by the local
clock.

## 4. The floor and `mochi status`

`mochi workspace new` refuses, before writing anything, when the file system holding the
workspaces has less free space than the floor. The floor is `MOCHI_DISK_FLOOR`: bytes,
or with a `K`, `M` or `G` suffix. It defaults to `10G`, and `0` turns it off. The
message names the floor and the commands that free space.

`mochi status` lists each workspace's files and build outputs, the object cache, the
free space and the floor. Sizes are apparent sizes: clones of the cache share their
blocks, so the disk use is lower than the sum.

## Trusted

Placing bytes (clone, hard link, write) and reading the clock, the free space and
modification times are shell, listed in `docs/TCB.md`. The decisions that can lose work
are made from proved facts: what a workspace holds against its base (`statusActs`), and
which cache entries may be used (`get_sound`).
