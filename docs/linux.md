# Mochi on Linux (C13 parts 1, 3, 6)

The experiment's machine is the Hetzner box `root@$MOCHI_HOST`: Ubuntu 26.04.1,
kernel 7.0, Ryzen 7950X3D (32 threads), 125 GB, `/` ext4 on md RAID1 (`md2`
over two NVMe drives). Everything below was run there on 2026-12-06.

## 1. Build from a clean checkout

The repository has no hosted remote yet, so a clean checkout comes from a git
bundle; with a remote, pass its URL instead.

```sh
# on a machine with the repository
git bundle create mochi.bundle main
scp mochi.bundle tools/linux/build.sh root@$MOCHI_HOST:/root/
# on the box (as root)
sh /root/build.sh /root/mochi.bundle /root/mochi main
```

`tools/linux/build.sh SOURCE [DEST] [REF]` is the whole procedure:

1. Check that `git` and `curl` exist (they come with Hetzner's Ubuntu image).
2. If there is no `cc`, `apt-get install -y --no-install-recommends gcc libc6-dev`.
   Lake compiles the C shim `spec/c/mochi_fs.c` with the system `cc`. Lean's bundled
   clang can't do it: run directly it lacks its builtin headers, and through `leanc`
   it lacks `fcntl.h`.
3. Install elan v4.5.0 into `~/.elan`, with no default toolchain and no
   changes to the shell profile.
4. `git clone -b REF SOURCE DEST`, then `elan toolchain install` the version in
   `spec/lean-toolchain` (v4.34.1).
5. `lake build` (the library: every definition and proof, 292 jobs), then
   `lake build mochi mogi`.

On `main` at `9407de1` this takes about 3 minutes on the box and produces
`/root/mochi/spec/.lake/build/bin/{mochi,mogi}`. `tools/cli_recover_test.sh`
passes there; run it with `TMPDIR` on ext4 (see the next paragraph).

**Keep stores on ext4.** On the box `/tmp` is a tmpfs, where the crash model's
ext4 assumptions don't apply. Put repositories, workspaces and run directories
under `/root` or `/srv`.

### The ext4 assumptions, checked (`tools/linux/ext4_check.sh DIR`)

| Check | On the box (`/root`) |
|---|---|
| filesystem | ext4 on `/dev/md2` |
| journalling mode | `data=ordered` (the default; not overridden), as in Ferrite's ext4 model |
| write barriers | on |
| md array | RAID1, clean, write-intent bitmap present (resync after an unclean shutdown) |
| flushes passed down by md | `md2` write cache `write back`, so md forwards flushes |
| member drives | both NVMe report `write through` (no volatile cache to lose) |
| `fsync` of a file, of a directory | ok |
| `renameat2(RENAME_NOREPLACE)` | refuses an existing target (EEXIST), renames onto a free name |

The swap protocol (`spec/Mochi/Swap/`) depends on `RENAME_NOREPLACE`, and the
kernel provides it. What can't be checked without pulling the power stays
trusted, as stated in `spec/Mochi/Swap/FS.lean`:
- the operations on one file, and on one directory, persist in order
- a torn write persists a prefix

With RAID1 there is one more trusted point: after an unclean shutdown, md's
resync gives each block that was in flight one member's version, so each member
must satisfy the model on its own.

## 3. Read sets from the kernel, not from the agent

`mochi land` needs the files an agent read in its workspace. They are taken from
the kernel's record of file opens, so the agent's own claims play no part.

- **Capture:** `tools/linux/mochi-reads ROOT >> LOG` (as root; build it with
  `cc -O2 -o mochi-reads tools/linux/mochi-reads.c`).
  - It puts a fanotify filesystem mark on ROOT's filesystem (`FAN_OPEN | FAN_ACCESS | FAN_ONDIR`).
  - For each event it resolves the event's fd to a path. If the path is under ROOT/ it
    prints `<pid> <o|r> <f|d> <path>`, line-buffered.
  - The log starts with `mochi-reads 2`. A line `lost` means that events were dropped,
    usually because the kernel's queue overflowed. The read set skips both lines.
  - Start one per run root, before any agent starts.
- **Read set:** `Mochi.Impl.ReadCapture.sliceReadSet root mochiPids start barrier log`
  (proved: `mem_sliceReadSet`, `sliceReadSet_sound`). It contains every file under the
  workspace root that a process other than `mochi` opened or read in the landing's slice
  of the log:
  - after the workspace's start mark and before the landing's barrier (below)
  - as workspace-relative paths (Mochi's `Path`)
  - without `.mochi*` or `.git`
  - each once
- **Start marks:** a mark is a line of the log recording `mochi`'s own open of a file in
  the workspace. `workspace new` writes `.mochi/created` and records that name in
  `.mochi/start`; a landing that lands records its barrier's name there
  (`Agent.checkoutActs`, `Agent.landWith`). The slice begins after the last such line
  before the barrier, so a workspace that lands twice, or one removed and re-made under
  the same name, does not carry reads into the next landing. A landing that fails does
  not move the mark, so its reads count for the next one. Without a mark (a workspace
  made before the capture started) the slice begins at the start of the log.
  - Before (`readSet` of the whole log before the barrier) reads were counted from the
    start of the run: sound, but every earlier round's reads came back as stale flags.
  - `isSlice_unique`: the slice is the only `s` with `log = pre ++ s ++ post`, `post`
    beginning at the first barrier line, `pre` ending at the last start mark before it.
  - Brute force: `tools/read_slice_check.py` (every log up to 4 events over a small
    alphabet, and random runs with failed lands and re-made workspaces).
- **Hook:** `spec/Mochi/Shell/ReadHook.lean`, active when `MOCHI_READS_LOG` is set.
  - Every `mochi` process first appends its pid to `$MOCHI_READS_LOG.mochi-pids`.
    This keeps `mochi`'s own reads out: a snapshot opens every file.
  - `ReadHook.capturedReads <workspace root>` writes a barrier file
    `.mochi-barrier-<pid>-<ns>` in the workspace, waits until the capture has logged it,
    reads `.mochi/start`, and returns the slice's read set and the barrier's name. fanotify
    delivers events in order, so every earlier open is logged by then.
  - `mochi land` and `mochi resolve` call `capturedReads` on the workspace root
    (`Main.agent`), and the result is the change's read set. Without the capture they
    fall back to the workspace's `.mochi/reads`.
- **What it counts:**
  - An open counts as a read, even for writing.
  - A file mapped with `mmap` reports its open but not its reads.
  - So the read set over-approximates what the change depends on. That can only add
    stale flags, never hide one.
  - `stat` without `open` is not seen.
  - Reads by the agent's own tooling inside the workspace (an editor, a test run) count.
    They really are reads of the workspace.
- **Tested on the box:** two workspaces under one root; the "agent" reads 2 of 4 files
  in one and runs `mochi snapshot` (which reads all 4). The read set
  (`readcheck`, a test driver) is exactly the 2 files, and the other workspace's read
  set is its own file.
- **macOS has no fanotify.** FSEvents reports only changes, not reads, so it can't be
  used. The equivalents are:
  - `fs_usage -w -f filesys` (root, DTrace-based; parse `open`/`read` lines for paths
    under the root)
  - the Endpoint Security framework (`ES_EVENT_TYPE_NOTIFY_OPEN`, which needs Apple's
    entitlement)

  Neither is implemented. The experiment's grid runs on Linux, and Claude termlings
  replicating the pilot on a Mac would need one of the two.
- **Trust:** `TCB.md`, "Read-set capture on Linux".

## 6. Concurrent landing

**Finding: the store is single-process today.** The shell takes no lock, and the
crash model (T10) runs one store process at a time. On the box
(`tools/linux/concurrent_store_check.sh`, `9407de1`):
- Two `mochi snapshot`s on one store at the same instant both print
  `change 1 landed` and exit 0, after which `mochi log` fails with
  `duplicate change 1`.
- With 8 writers × 20 rounds, 3 of 160 snapshots exit 0, and none is readable afterwards.

So concurrent landing needs the store protocol serialised. The natural form is an
exclusive lock (`flock` on a file beside `.mochi`), taken by each `mochi` process
for its one run of the store protocol and released when it exits. A process is
a single command, never an agent's turn, so no lock spans a turn. With that,
the proved single-process model applies to each locked section.

That is part of `mochi land` (C13 part 2, m1-forge).

**Fixed by `lockStore` (m1-forge):** each `mochi` process holds `.mochi/lock` for its one
run of the store protocol.

**Stress test, through the real agent commands** (`tools/linux/stress_land.sh MOCHI
MOCHI_READS DIR [ROUNDS]`, C13-Q1, on the box at `6fe0dc1`). It covers 3, 5 and 8 workspaces
on one repo, with the fanotify capture running and `MOCHI_READS_LOG` set, so each land's read
set comes from the kernel (`Main.agent` calls `ReadHook.capturedReads` for `land`/`resolve`).

Each round:
- every workspace is made with `mochi workspace new wI-R --base head --json`;
- a simulated agent reads its neighbour's `doc-J.txt` and appends to its own `doc-I.txt`;
- half the workspaces land at the same instant while the rest are mid-turn, then the rest land.

It fails if:
- the landers take longer than `LAND_SECS` (60 s) while others are mid-turn
- a land exits other than 0 or 3
- a land's `reads` differ from {`doc-I.txt`, `doc-J.txt`}
- the log holds fewer changes than were acknowledged
- no land is flagged stale
- `mochi log` can't read the store
- `mochi recover` changes the store

Result, 10 rounds each:

| N | lands acknowledged | flagged stale | changes in the log |
|---|---|---|---|
| 3 | 30 / 30 | 13 | 39 |
| 5 | 50 / 50 | 24 | 59 |
| 8 | 80 / 80 | 35 | 89 |

- Every read set was exactly the agent's two files. `mochi`'s own walk and the other
  workspaces' opens were excluded.
- The log also holds the base and the `merge heads` changes that `workspace new` makes when
  `main` has several heads.

**Read sets per landing (branch `read-slice`, on the box 2026-12-06).** The stress test now
also has, per N, a workspace `keep` that lands every round and a workspace `again` that is
removed and re-made under the same name every round; each round both read that round's
`doc-K.txt` and append to their own file, and their `reads` must be exactly that round's.

| N | binary | lands acknowledged | flagged stale | failures |
|---|---|---|---|---|
| 3 | `6fe0dc1` (whole-log read set) | 32 / 50 | 18 | 18: `keep`, `again` in rounds 2–10 carry every earlier round's `doc-K.txt` |
| 5 | `6fe0dc1` | 52 / 70 | 23 | 18, the same |
| 8 | `6fe0dc1` | 82 / 100 | 41 | 18, the same |
| 3 | `read-slice` (`sliceReadSet`) | 50 / 50 | 25 | none |
| 5 | `read-slice` | 70 / 70 | 35 | none |
| 8 | `read-slice` | 100 / 100 | 53 | none |

(Acknowledged counts only lands whose read set was as expected. A failed check is not a lost
land: every land exited 0 or 3 and the log held every change in both runs. `keep` is flagged
stale every round, rightly: its files are its own last landing's, and each round's `doc-K.txt`
has since changed on `main`.)

**Edits that conflict no longer serialise the agents.** If every agent appends to one shared
file, `main` gets a conflicted head. Before `merge-heads`, a workspace made from that head had
base `head <frontier>`, and `land` refused it once the frontier moved, so only one lander per
round got through. Now `mochi workspace new NAME --base head` on a conflicted head first lands an
empty merge of the heads (`mochi merge-heads`, through the landing engine) and bases the workspace
on that change, so later landings are not refused. The refusal remains only for workspaces made
by older binaries.

**Display (fixed in 2fb3eb0):** a land's `reads` used to show a conflicted or re-created file as
`(removed file N)`. `showKey` now falls back to the file's last known path in the tree ops.
