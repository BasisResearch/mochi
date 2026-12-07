# Trusted computing base

Everything executable in `spec/` is either the spec or proved equal or
refining to it, except the functions listed here. The shell that talks to the
operating system is unverified. Entries have no logic of their own except the
few decisions `runProc` and `main` make, listed in their rows. The crash
model (`spec/Mochi/Crash/`, T10) covers every command: the shell only
performs the system calls the proved protocol asks for. When the L/syscall work
lands, these entries go.

## `mochi` (`spec/Main.lean`, with the store shell in `spec/Mochi/Shell/Store.lean`)

`readArr`, `walk`, `perform`, `fsyncPath`/`truncatePath`, `sys`, `ckLoop`/`ckWrite`, `performAll`, `codeOf`, `runProc`, `readOrEmpty` and `lockStore` live in `spec/Mochi/Shell/Store.lean` (moved unchanged, C18), so `mochid` shares them.

| Function | What it does |
| --- | --- |
| `walk` | Lists every regular file under a directory, recursively, as (path components, bytes). It does not enter a directory whose name `Cli.skipDir` (core) rejects. Order is irrelevant: the core sorts. |
| `fsyncPath`, `truncatePath` | The C shim `spec/c/mochi_fs.c`: `fsync` (`fcntl(F_FULLFSYNC)` on macOS) of a file or directory by path, and `truncate`. Lean's runtime has neither. |
| `sys` | Performs one system call of the crash model (`Mochi.Crash.Call`) on `.mochi/<name>` and returns its `Ret`: read, create (`eexist` if present), rename, write at offset 0, append, truncate, `fsync`, unlink, `fsync` of `.mochi`, `mkdir .mochi`, `fsync` of `.`. Any exception is `err`. Trusted to behave as the model's `Step` (`spec/Mochi/Crash/FS.lean`), including that the real file system meets the model's assumptions. |
| `performAll` | Performs a command's messages (`perform`). |
| `runProc` | One `mochi` process: follows `Mochi.Crash.walNext` from `.bootO`, performing each call with `sys`; when the boot reports, asks the core (`make`, see `main`) for the command's batch, messages and checkpoints; supplies the batch once when `wal` asks; prints the messages and then writes the checkpoints (`ckWrite`) only after the acknowledgement (or at once if there is no batch); exits when `wal` asks for another batch or stops. Its calls follow `walNext` exactly (`Mochi.Crash.Run`/`CliTrace` are this as relations: `cli_exec`, `cli_t10`, `cli_t10_stable`), but it does decide, unproved: it supplies the batch only once, prints the messages only after `.ack` (so output means durable: shell logic, not a theorem), exits on the next `recv` or `.stop`, and reports an error if a begun batch was not acknowledged. |
| `readArr` | Reads `.mochi/head` as a `ByteArray` (`IO.FS.readBinFile`, no conversion); an absent file reads as empty. |
| `perform` | Performs one `Cli.Action`: write bytes to stdout, a message to stderr, create a directory, append bytes to a file (open in append mode, write, flush), or overwrite a file. Also (C13): `appendAfter` appends to a file outside the store (the event log), `rmtree` removes a directory tree if it exists, `exit` does nothing (it is read by `codeOf`). |
| `ckLoop`, `ckWrite` | Write each checkpoint to `.mochi/head` by stepping `Mochi.Crash.ckNext` from `.begin b` (of its `toList`: the crash model's writer takes a byte list), performing each system call with `sys`, until it reports or stops (`ckpt_atomic` is about this program). A failed write is not an error: the next load replays. |
| `forge` | `mochi forge QUERY`: parses the query with `Forge.Api.parseQuery`, refuses a missing `.mochi`, reads `.mochi/head` with `readArr`, and runs `runProc` with a `make` that runs `Forge.Fast.serveC` as `shellServe` does: through the checkpoint, without the objects first, with them if asked. It keeps the plain actions and passes them through `Mochi.Crash.batchOf`, with no checkpoint written. `Forge.Fast.serveC_eq`: on files `mochi` produced, this prints exactly `Forge.Api.serve`, whose batch is always empty (`Forge.Api.forge_readonly`). So the process only boots and prints one JSON answer (`Forge.Api.serve_decode`). |
| `readOrEmpty` | Reads a file as bytes; an absent file reads as `[]`. Used for `DIR/.mochi/base`. |
| `agent` | `mochi workspace`, `land`, `conflicts`, `resolve` (C13): walks the command's directory (`ACmd.dir?`) if it exists, reads its `.mochi/base` and `.mochi/reads`, C17's gate inputs `.mochi/pinned`, `.mochi/facts` and `WS/.mochi/facts` (all empty if absent, and then the gate reports that it did not run) and the clock (`Std.Time.Timestamp.now`, milliseconds since the epoch, used only for event timestamps), then runs `runProc` with `make` = `Mochi.Crash.batchOf` of `Agent.runA` and no checkpoint. The core decides everything else, including the exit code and the event lines. |
| `codeOf` | The process's exit code from performed messages: the core's last `exit` if there is one, else 0 unless a message was an error. `runProc` uses it for the messages it performs (after the acknowledgement, or at once without a batch). |
| `lockStore` | If `.mochi` exists, opens `.mochi/lock` and takes an exclusive `flock` on it. Unproved decision: `mochi` processes run one at a time, which is the store protocol's model (one process); parallel agents would otherwise load the same state and both write change `n + 1`. |
| `run` | For `checkout`/`land`/`conflicts` (`Agent.parseA`), refuses (unproved) if there is no `.mochi`, then calls `agent` (no checkpoint is written; the next command replays the records since the last one). Otherwise: For `search ARGS`, refuses (unproved) if there is no `.mochi`, then runs `runProc` with a `make` that has no batch and no checkpoint and whose messages are `Search.run ARGS` (proved core, `spec/Mochi/Search/`) on the bytes the boot reported: a read-only command. Sends `forge ...` to `forge`. Otherwise calls `Cli.parse`; reads `.mochi/head` with `readArr`; decides (unproved) to refuse commands other than `init`/`recover` when there is no `.mochi`, and gives `init`/`recover` a `make` with no batch; for `snapshot DIR`, runs `walk DIR`; runs `runProc` with the command's `make`, which runs `Fast.runCB` on the head and the reported log without the objects, and again with the reported objects only if asked (as `CkptRefine.shellRun`), and splits its actions into `Mochi.Crash.batchOf` of the plain actions and the checkpoints; exit code 0 unless a message was an error or the protocol stopped. |
| `main` | Takes the lock (`lockStore`), calls `run`, and releases the lock after it returns (using the handle there keeps it open until then). |
| `agentInput` | What `agent` reads for a command (the walk, `.mochi/base`, `.mochi/reads`, the clock), shared with `remoteAgent`. |
| `remoteToken`, `httpPost` | C18: the bearer token (`MOCHI_TOKEN`, else `~/.config/mochi/token`); POST bytes to a URL with `curl` (token through a temporary 0600 header file) and return the response body, or an error if curl exits non-zero. Only curl's exit status is trusted; the body is decoded and checked by the core. |
| `remoteAgent` | `CMD --remote URL` (`Remote.takeRemote`): reads the input as `agent` does, POSTs `Remote.encodeReq (.agent cmd inp)` to `Remote.endpoint URL`, performs `Remote.clientActs cmd (decodeResp body)` (proved: exactly the local command's client messages, `client_performs`, if they stay in the workspace; otherwise a refusal), exit code by `codeOf`. |
| `bootRead` | Follows `walNext` from boot until it reports, performing each call with `sys`; returns `loadedOf`. A process of the protocol with no batch. |
| `pull` | `mochi pull [URL]` (URL from the argument or `.mochi/remote`): `bootRead`, POST `Remote.pullReq` to `Remote.readEndpoint`, then `runProc` with `make` = `Remote.pullMake` (the core checks the store is unchanged, the reply's frames and that the result loads, `pullApply_batch`). |
| `clone` | `mochi clone URL [DIR]`: refuses a `DIR` with a store, creates `DIR`, changes into it, runs `pull` (the boot creates the store), and on success writes `URL` to `.mochi/remote`. |
| `savedRemote` | Reads `.mochi/remote`. |
| `run` (C18 part) | Sends `clone`/`pull` to the functions above; if the arguments contain `--remote URL`, parses the rest with `Agent.parseA` and calls `remoteAgent`. |

Also trusted, as for every Lean program: the Lean compiler and runtime, the
conversions `ByteArray.toList`/`List.toByteArray` at the shell boundary, and
`IO` primitives.

Not in the shell: everything under `spec/Mochi/Impl/` is pure Lean. Its
status is not uniform:

- **Proved** against `spec/Mochi/Spec`, `Lines`, `Tree` and `Store` (see
  `docs/plan-m1-core.md`): the codecs, object store, log framing, snapshots,
  flattening, the store refinement and the line diff.
- **The shell's contract, proved against:** `CliIO.Disk.perform` models what
  the shell does to the two files (append concatenates, write replaces).
  `load_init`, `load_snapshot`, `load_merge` and `reach_built` prove that the
  files `mochi` writes reload to exactly the state it computed, a store built
  by `mochi` commands; `show_file` proves `show PATH` prints the checked-out
  bytes. `parse`, `usage` and the `log` formatting are the CLI's syntax and
  output format, their own specification.
- **Untrusted by design:** `Workspace.lcsPairs` proposes an LCS; `validPairs`
  checks it before use, and correctness never depends on it.

The shell's `walk` output is checked by `Cli.wfB` (proved sound,
`CliInv.wfB_sound`) before a snapshot, so a malformed walk is refused, not
trusted.

## Read-set capture on Linux (C13 part 3; `docs/linux.md`)

| Entry | What it does | Logic of its own |
|---|---|---|
| `tools/linux/mochi-reads.c` | fanotify filesystem mark on the run root: for every open or read of a path under the root, by any process, prints `<pid> <o\|r> <f\|d> <path>` | the prefix test "path is under ROOT/", and choosing `f`/`d` by `fstat` |
| `ReadHook.registerPid` (`spec/Mochi/Shell/ReadHook.lean`, called first in `main`) | appends the process's pid to `$MOCHI_READS_LOG.mochi-pids` | none |
| `ReadHook.capturedReads` | writes a barrier file under the workspace, waits until the capture logs it, then reads the workspace's start mark (`.mochi/start`) and the pid list, and passes them, the barrier's name and the whole log to `ReadCapture.sliceReadSet`; returns the read set and the barrier's name | the wait (10 s, then an error). Which lines count is proved, not shell logic: `ReadCapture.sliceReadSet` is exactly the paths read in the slice after the workspace's last start mark and before the barrier, by processes other than `mochi` (`mem_sliceReadSet`, `isSlice_unique`, `sliceReadSet_sound`; it is contained in the whole-log `readSet`, `sliceReadSet_sub`). The start marks are written by the core: `.mochi/created` at `workspace new`, and a landing records its barrier in `.mochi/start` only if it landed (`Agent.checkoutActs`, `Agent.landWith`) |
| `tools/linux/build.sh` | clean-checkout build: gcc if missing, elan, the pinned toolchain, `lake build` | none |

Trusted about the kernel: fanotify reports every `open` and `read` under a
filesystem mark, in order per group (the barrier relies on this); `stat` without
`open` is not reported; a file mapped with `mmap` reports its open but not its
reads, which is why the read set counts opens.

## Known gaps in the `mochi` shell

- Every command runs the store protocol (`spec/Mochi/Crash/`): T10 and
  stability hold of everything the CLI reports (`cli_t10`, `cli_t10_stable`),
  and a command's output is printed only once its change is durable. A torn
  tail or a leftover `dirty` marker is recovered by the next command.
- `init` no longer empties an existing store (it boots it); `Cli.run .init`'s
  writes describe its effect only on a directory without a store.
- The model's assumptions are trusted (`spec/Mochi/Crash/FS.lean`), including
  that a failed `fsync` of the parent directory does not drop the pending
  `mkdir .mochi`.
- **One process at a time.** The crash model runs one process of the store
  protocol at a time (`Node.lean`), and the shell takes no lock. Concurrent
  `mochi` processes on one store lose acknowledged changes: two simultaneous
  `mochi snapshot`s both print `change 1 landed` and exit 0, and afterwards
  `mochi log` fails with `duplicate change 1`
  (`tools/linux/concurrent_store_check.sh`, 2026-12-06 on the Hetzner box).
  C13's concurrent landing (part 6) needs the store protocol serialised, for
  example by an exclusive lock held for the duration of one store process and
  never across an agent's turn.
- The checkpoint is written only after the command's batch is acknowledged,
  so it never covers records that are not durable. `runC_refines` (`CReach`)
  models crashes of the checkpoint, not recovery of the log; that composition
  rests on this ordering in `runProc` (shell logic, not a theorem), and the
  writer and the store protocol are proved separately (`ckpt_atomic` assumes
  `.mochi` is durable, `CkWF.dir`).
- Symlinks are followed by `readBinFile`; special files are skipped.
- The lock is advisory (`flock`): only `mochi` processes respect it. It is
  released when the process exits, however it exits.
- `mochi checkout` and `land` write workspace files and `DIR/.mochi/base`
  through `perform` (`write`, `mkdir`). The core refuses to emit a write that
  names a store file (`Agent.safeWrite`), so these never change the store
  (`checkout_neutral`, `conflicts_neutral`, `land_store`).

## `mochid` (`spec/Mochid.lean`, C18; `docs/mochid.md`)

| Function | What it does |
| --- | --- |
| `readRequest` | Reads one HTTP request from stdin: byte by byte until `Http.headEnd` finds the blank line (at most 64 KiB), `Http.parseHead` for the head, then exactly `Content-Length` bytes (at most 1 GiB). Malformed, oversized or short requests get a 400/413 response. |
| `send` | Writes response bytes to stdout and flushes. |
| `interp` | Interprets the proved machine `Remote.pNext`: `call` → `sys`; `emit`/`recv` → continue; `deliver p` → `performAll p.server`, then `send (Http.render route p.reply)`; `fail r` → send `r`, exit 1; `done` → exit 0. It decides nothing: when to reply (only after `ack` for a batch, `deliver_acked`) is the machine's. |
| `main` | `readRequest`; `Http.route`; for routes without a request, sends the response at once; refuses if there is no `.mochi`; otherwise takes the store lock (`lockStore`), reads the checkpoint `.mochi/head` and the clock, runs `interp` with `mk` = `Remote.plan now ck req` from `Remote.pInit`, and releases the lock. |

Trusted around it: systemd socket activation (one process per connection,
the connection as stdin/stdout, cwd `/srv/mochi`, user `mochi`), Caddy (TLS
for mochi.kirancodes.me; refuses `POST /api/v1` without the bearer token;
forwards `/api/*`), and `mochi-after-land` (unverified mirror glue: runs
`mogi export`, whose result is checked by `exportCheck_sound`, chains the
exported tree onto `mochi-main` with `git commit-tree`, pushes, rebuilds the
forge page). `tools/remote/inetd.py` is a test harness, not shipped.

### `mochid serve`: the daemon (C18 daemon)

| Function | What it does |
| --- | --- |
| `worker` | Interprets the proved daemon machine `Remote.dNext` with `mk = Remote.planOn` on one thread. `call` → `sys`; `emit`/`recv` → continue; `wait` → take the next landing job from the queue, set `planning` (start time, resident memory), compute the next state (which computes the plan) on its own task, then clear `planning`. If that took longer than `landHardMs`, it answers "not landed" and stays at the waiting state, which is the machine without that step. `publish S` → set the snapshot reference; `deliver p S` → `performAll p.server`, set the snapshot, answer the job with `Http.render`; `refuse r` → answer the job with `r`; `done` → answer, exit 1 (systemd restarts; boot recovers). It never chooses when to reply: replies come from `deliver`, after `ack` for a batch (`daemon_acked`). |
| `handle` | One connection. Reads the head with `recvBy` (by `headMs`, at most `headBytes`), `Http.parseHead`, `checkHead` (411/401/413 before any body byte), `admit` (503 when the class is full), then reads exactly `Content-Length` body bytes by a deadline (`bodyGraceMs` + length / `bodyRate`). `Http.route`/`reqOf`, then: an agent request on the landing route goes to the worker's queue and waits for its answer; anything else is `serveRead`. |
| `serveRead` | Takes the current snapshot, computes `Http.render rt (planOn now req S).reply` on its own task, answers it, or `503` at `readSoftMs`. The read slot is held until the computation ends. |
| `watchdog` | Every 100 ms. A landing still being planned past `landHardMs`, or whose resident memory grew by more than `landMemBytes` (Linux `/proc/self/statm`; none on macOS), is answered "not landed", and the daemon exits 75. Such a landing has had no system call of its own: the cap applies only while `planning` is set, before the machine is stepped on the plan. A read running past `readHardMs` also makes it exit 75. A stop is a crash for T10 (`daemon_run`), so acknowledged landings survive and the restart rebuilds the cache (`daemon_snaps`, `restart_extends`; checked by `daemon_crash_test.sh`). |
| `acceptLoop`, `serve` | Takes the store lock for the daemon's life, reads the token file, starts the worker and waits for the first published snapshot (boot and recovery), starts the watchdog, listens on 127.0.0.1 (`Std.Async.TCP`, libuv), and admits connections (`admitConn`, else 503 at once). `limitsOf` reads overrides of `Limits` from the command line. |
| `recvBy`, `readHeadBy`, `readBodyBy`, `sendClose` | Receive with a deadline (`Selectable.one` of the socket and a timer), accumulate a head or body, send and shut down. |

Trusted around it: `Std.Async.TCP` and libuv, Lean's tasks, `Std.Mutex` and
`IO.Ref`. The snapshot reference holds an immutable value, so a reader sees
one whole snapshot. Also trusted: systemd (`mochid.service`: `Restart=always`,
`MemoryMax` as a backstop), and Caddy as above, including its own header
timeouts in front of the daemon's. Token comparison is plain string
equality.

## `mogi` (`spec/Mogi.lean`)

| Function | What it does |
| --- | --- |
| `gitText` | Runs `git -C <dir> <args>` and returns its stdout as text. Used for `rev-parse --show-object-format` and `rev-parse <rev>^{commit}`. |
| `gitBatch` | Runs `git rev-list --objects --no-object-names <args> \| git cat-file --batch` through `sh` and returns stdout as bytes. |
| `readBytes` | Reads a file as bytes; an absent file reads as `[]`. Used for `.mochi/objects` and `.mochi/log` with `--mochi`. |
| `readArr` | Reads `.mochi/head` as a `ByteArray` (`IO.FS.readBinFile`, no conversion); an absent file reads as empty. |
| `perform` | Performs one `Cli.Action`, exactly as `mochi`'s `perform` does (stdout, stderr, mkdir, append, overwrite, and C13's `appendAfter`, `rmtree`, `exit`). |
| `lockStore` | As `mochi`'s: an exclusive `flock` on `.mochi/lock` while `mogi export` reads the store files. |
| `gitFastImport` | Runs `git -C DIR fast-import --quiet --force` with the core's stream on stdin; true if git exits 0. What git writes is checked afterwards, not trusted. |
| `exportMain` | `mogi export` (C13 part 5): reads `.mochi/objects` and `.mochi/log` under the lock, gets `main`'s files from the core (`Export.exportFiles`), the object format with `gitText`, the clock (commit time), runs `gitFastImport` on `Export.fastImport`, asks git for the branch's commit (`gitText rev-parse`), reads that commit's objects back (`gitBatchCommits`), and prints the result of `Export.exportCheck` (proved: `exportCheck_sound`). |
| `main` | Sends `export ...` to `exportMain` (`Export.parseExport`). Otherwise calls `parseArgs` and the functions above, then `runImport` (prints the report) or, with `--mochi`, `runImportMochi` (performs its actions); sets the exit code. |

Nothing these return is trusted. `runImport` (proved core,
`spec/Mochi/Git/Mogi.lean`) parses the batch stream itself and files every
object under the hash it computes (`verified_ofBatch`), so wrong or malicious
output from git can only make objects missing. Parsing the format and commit
names (`HashFn.ofFormat`, `unhex`) also happens in the core.

Also trusted, as for every Lean program: the Lean compiler and runtime, the
`git` and `sh` binaries' exit behaviour (not their output), and the C
implementations behind `ByteArray`, `Std.HashMap` and `IO`.

## Lean facts in process (C17; `docs/proof-plan-c17.md`)

Mochi imports Lean as a library and runs the elaborator on the repository it
is storing. `spec/Mochi/Shell/LeanFacts.lean` is the only part that does.

| Entry | What it does | Logic of its own |
|---|---|---|
| `elabMod` | Elaborates one module's *text* with `Lean.Elab.runFrontend`, imports resolved from the olean cache earlier modules wrote, and writes its olean. Sets `enableInitializersExecution` first, because `withImporting` clears the flag when it returns | none; the order comes from `Facts.order`, which `Facts.ordered` checks |
| `projectWhere`, `project`, `ownDecls` | For every constant of an environment, calls the proved `Facts.ofConstWith`/`ofGeneratedWith`/`ofImportedWith` with its name, kind, type, value, source range and the module it came from | choosing a repository path (the module is one of the repository's) over none, and which of the three constructors applies |
| `refNames` | A constant's references without duplicates. A performance measure only: the graph reads references by membership (`Facts.uses_congr_refs`), so no answer depends on it | none |
| `importedBase` | Imports the toolchain modules `Facts.externalImports` names and projects them once | none |
| `elabSlice`, `elabOwn`, `rawOfFiles` | Elaborate the repository, or a slice of it, in the checked order. A slice per process: each in-process elaboration imports its dependencies afresh and runs their initializers, which leaves global state behind that cannot be freed | none |
| `readRaw`, `readGroup` | Read the whole report off the oleans: the inner modules and the toolchain in one import, then each of `Facts.rootModules` in its own, because two `lean_exe` roots both declare `main` and cannot go into one environment | the grouping, which only decides what is imported together |
| `rawIncr` | The incremental pass: reuses a module whose cache entry is `Facts.ModCache.freshIx` (the index form of the core's rule, proved equal to it by `freshIx_eq`) and elaborates every other, maintaining `Facts.ifaceIx` | none |

Trusted about Lean: that `runFrontend` elaborates a module as `lean` would,
that `Environment.constants` holds exactly the constants it elaborated, that
`declRangeExt` reports where each was written, and that elaboration is
`Facts.ElabLocal` — what it reports for a module is determined by the
module's source and the interfaces of the constants its report refers to.
`ElabLocal` is a hypothesis of `Facts.incrRaw_eq`, not an axiom: without it
the incremental report is simply not claimed to be the full one.

## `leanfacts` (`spec/LeanFacts.lean`)

| Function | What it does |
| --- | --- |
| `readBytes` | Reads a file as bytes; an absent file reads as `[]`. Used for `.mochi/objects` and `.mochi/log`. Unlike `mochi search`, `leanfacts` does not run the store protocol: it reads the two files as they are, so a torn tail is reported as a load error instead of being recovered. |
| `sysroot` | The Lean toolchain to elaborate with: `LEAN_SYSROOT` if set, else `lean --print-prefix`. The override matters because `leanfacts` runs in the store's directory, where elan would otherwise pick the default toolchain and not the one the binary was built with. |
| `graphOf`, `elabFacts` | Runs the elaborator (`rawIncr`) on the repository's Lean files and builds `Facts.Graph`. `elabFacts` reads the incremental cache from `.mochi/facts-cache/cache.bin` and writes it back (`Facts.parseCache`/`renderCache`, a proved round trip); an unreadable cache is empty, which only costs re-elaboration. |
| `walkWs` | Every `.lean` file under a workspace (`.mochi` and `.lake` not entered), as `mochi`'s `walk` does. A workspace's facts come from its files, not from the store: the agent's edits are not in the store yet. |
| `write` | `leanfacts DIR write` elaborates `main` and writes `.mochi/facts`; `leanfacts DIR write WS` elaborates workspace `WS` and writes `WS/.mochi/facts`. Each is `Facts.renderFactsFile` of the proved `Facts.factsOf` and the change the facts are labelled with (`main`'s tip, or the workspace's base from `.mochi/base`). These are the gate inputs `mochi land` reads; nothing else writes them, and `facts_eq_f_log` is why any agent can recompute and check them. |
| `gate` | `leanfacts DIR gate` recomputes the gate for the last landing exactly, from the store: the Lean files of `main` without the landing and of the head (the proved `Facts.gateSources`), elaborated, through `Facts.gateVerdictAt`. Prints the verdict, exits 3 if flagged, and leaves `main`'s facts in `.mochi/facts` for the next landing. |
| `main` | Loads the store with `Fast.FState.load`, takes the Lean files from C9's `Search.fastSource` (`facts_twin`: the source the log replays to), and prints the answer of one proved query: `facts`, `obligations`, `axioms`, `deps`, `uses`, or the P1-P3 `gate` report between two landed changes. Read-only: it writes nothing but the olean cache under `.mochi/facts-cache`. |

## Test drivers (not shipped)

`spec/GitTest.lean` (`gittest`), `spec/ImplCheck.lean` (`impl_check`, the
randomised differential checks), `spec/Prof.lean` (`prof`, phase timings) and
`spec/LandProf.lean` (`landprof`, the phases of `mochi land`) and
`spec/FactsCheck.lean` (`factscheck`, C17's axiom, text-reader and
incrementality checks) read files and print results; they are evidence, not
part of any binary.

`@[csimp]` lemmas (`LSnap.apply_eq_applyF`, `FState.submit_eq_submitF`,
`Agent.addC_eq_addCF`, `Agent.declReads_eq_declReadsF`, `Agent.spanIn_eq_spanInF`,
`Agent.landChecked_eq_landCheckedF`)
make the compiler run a faster function in place of a reference one; each is a
proved equation between the two constants, so nothing is added to the TCB.
