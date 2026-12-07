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
  - Start one per run root, before any agent starts.
- **Read set:** `Mochi.Impl.ReadCapture.readSet root mochiPids log` (proved:
  `mem_readSet`, `readSet_sound`). It contains every file under the workspace
  root that a process other than `mochi` opened or read:
  - as workspace-relative paths (Mochi's `Path`)
  - without `.mochi*` or `.git`
  - each once
- **Hook:** `spec/Mochi/Shell/ReadHook.lean`, active when `MOCHI_READS_LOG` is set.
  - Every `mochi` process first appends its pid to `$MOCHI_READS_LOG.mochi-pids`.
    This keeps `mochi`'s own reads out: a snapshot opens every file.
  - `ReadHook.capturedReads <workspace root>` writes a barrier file
    `.mochi-barrier-<pid>-<ns>` in the workspace, waits until the capture has logged it,
    and returns the read set of the log up to that point. fanotify delivers events in
    order, so every earlier open is logged by then.
  - **`mochi land` (m1-forge) should call `capturedReads` on the workspace root and
    record the result as the change's read set.**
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

**The stress test is ready** (`tools/linux/stress_land.sh MOCHI DIR [ROUNDS]`), for
3, 5 and 8 workspaces on one repo. Each round, every workspace edits its own file
and one shared file. Half land at the same instant while the rest stay mid-turn,
then the rest land. It fails if:
- a land takes longer than `LAND_SECS` (30 s) while others are mid-turn
- a land exits non-zero or prints non-JSON
- the log holds fewer changes than were acknowledged
- `mochi log` can't read the store
- `mochi recover` changes the store

It uses the C13 CLI as specified (`mochi workspace new <name> --base main --json`,
`mochi land --json`). Until that CLI exists it exits 3, "blocked".
