# C27-R-fuzz: a property-based tester of the real CLI against a real mochid

fuzz, 2026-12-14. The lead's brief: today's correctness bugs were in places no theorem
covers — the trusted shell (lock files, disk appends) and replies that disagree with
their effects. tests writes the specs; this catches what specs can't, by driving the
real binaries.

## The harness

`tools/fuzz/mochifuzz.py` (one file, no dependencies beyond python3) drives the real
`mochi` and `mochid` on a throwaway store. Every client step is one process under
`systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0`; faults kill only by
the PID of the process they mean to kill (the step writes its own `$$` to a pid file
and the harness kills that). Nothing ever touches production: the store is `mochi init`
in a fresh directory and `mochid` is served on a port taken by binding one.

```
tools/fuzz/mochifuzz.py run    --seed N [--steps K] [--users 2..4] [--faults 0|1]
tools/fuzz/mochifuzz.py sweep  --from A --to B [--keep-going] [--allow REGEX]
tools/fuzz/mochifuzz.py replay TRACE.json          # deterministic re-run
tools/fuzz/mochifuzz.py shrink TRACE.json          # ddmin to a minimal op list
tools/fuzz/diskfull.sh  [FROM TO STEPS SIZE]       # the same, on a small tmpfs
tools/fuzz/summarise.py DIR...                     # the op mix and findings of a sweep
```

Binaries under test default to `spec/.lake/build/bin/{mochi,mochid}` of the workspace
it sits in, so it tests what you just built. `mochi upgrade` cannot install the
published client on this NixOS host (C27-R-client-upgrade-nixos, done), so the
binaries here are `lake build mochi mochid mogi` at base 1292.

### What it generates

Two to four users, each a directory of its own. Some are full clones
(`clone --full`), some `--head`, some `--checkpoint`, some a bare working directory
with no store at all — the four shapes a real agent can be in. Each user makes
workspaces and drives: `clone`, `pull`, `workspace new` (`--base head`, `--base N`,
`--from WS`), `workspace rm`, `land` (text and `--json`), `conflicts`, `resolve`
(picking ours, theirs, a merge of both, or an emptied file), `refresh`,
`workspace status`, `diff`, `log`, `show`, `fetch-history`, and `.mochi/reads`
declarations (which is what makes staleness happen).

Edits are: append a line, replace the Nth line, **two users replacing the same line**,
delete a file, rename a file, truncate a file to empty, create an empty file, write a
binary file (200 random bytes with NULs and 0xff). Every line a user writes carries a
unique token (`TOK-<user>-s<step>-n<k>`), including inside binary files, so bytes can
be followed.

### What it injects

| fault | what it does |
| --- | --- |
| `kill_land` | SIGKILL the landing client by PID, 0.02–0.9 s in |
| `kill_pull` | SIGKILL the pulling client by PID (the clone's own store append) |
| `kill_daemon` | SIGKILL **mochid** by PID partway through a land, then restart it |
| `stale_lock` | plant a `.mochi/lock` holding a PID that is not running, server side or clone side, then run a command |
| `lock_while_down` | stop mochid, leave a stale `.mochi/lock`, start it again (the C27-R-bug-audit bug-1 shape) |
| `concurrent` | two users land at the same moment, from separate processes |
| `fsize_land` | `ulimit -f` so the client's own writes fail partway |
| `fill_disk` | write 1–4 MB into the workspace, fill the store's file system to **0 B free**, land, then free it |

`fill_disk` is real ENOSPC, not a simulation: `tools/fuzz/diskfull.sh` makes a small
tmpfs inside a user namespace with `bwrap --size`, so there is a file system that is
safe to fill and the real disk cannot be touched. `mochifuzz.py --diskfull` refuses to
run anywhere the output directory is on a file system larger than 2 GB.

### What it checks, after every step

* **P1 store-loads.** A private copy of the server's store (reflink, `.mochi/remote`
  and `.mochi/lock` removed) must still answer `mochi log`. Every clone must still
  answer `mochi log` in its own directory. After a fault, mochid must still answer.
* **P2 reply = effect.** A reply that refuses (any exit that is not 0 or 3) must have
  left `.mochi/objects`, `.mochi/log` and `.mochi/events.jsonl` byte-identical. A land
  that says it landed change N must have change N in the log. A land that exits flagged
  must have its `L<N>` item open in `conflicts`. `workspace new` must have written the
  number of files it says. `workspace status --json` must not say `clean` and also list
  changed paths. A `resolve` that exits 0 must have closed the ids it names.
* **P3 no-lost-bytes.** Every token that was in a workspace when a `land`, `resolve`
  or `refresh` did not refuse must afterwards be findable on main, in some workspace
  (conflict sides included), or in a side the reply wrote. Deliberate removals are
  tracked by the generator and retired, so a line the fixture itself deleted is never
  counted as lost.
* **P4 clone-prefix.** Every full clone's `.mochi/objects` and `.mochi/log` must be a
  byte-prefix of the server's (length and bytes, with the first differing byte
  reported).
* **P5 acked-durable.** Every change id a reply said it landed must still be in the
  server's log at every later step — in particular across a mochid SIGKILL, a stale
  lock and a full disk.

A failing run writes the whole op trace, is replayed deterministically, and is shrunk
by delete-ops ddmin to a minimal op list, which is then hand-written as a standalone
`sh` regression under `tools/fuzz/regress/`.

### What it does NOT cover (so nobody reads more into a PASS than is there)

Small stores only (tens of changes, 7 paths) — nothing here says anything about the
memory or time behaviour C27-R-client-ux and C31-G7 measure. No `mogi`, no forge HTTP,
no `claim`/`release`/`obligations` beyond calling them, no build-cache, no Lean gate,
no unicode or very long paths yet, no power-loss (only SIGKILL, so the page cache
survives), and no `snapshot`/`merge`/`merge-heads` on a clone, because those make the
clone diverge on purpose and P4 would be wrong to complain. `tools/crash_check.py` and
`tools/crash_cli_check.py` already brute-force the power-loss protocol in the model;
this is the complementary end of the same question.

## Findings

### 0. LOST USER BYTES: `mochi refresh` deletes a workspace edit at a path main removed

**Confirmed, shrunk from 36 ops to 6, reproduced standalone, scoped, and reported to the
lead the moment it was confirmed. Not fixed (the lead routes core bugs).**

`mochi refresh WS` **deletes a workspace file whose path main has removed**, destroying
the workspace's uncommitted edit to it. It exits **0**, says **"keeping its edits"**,
lists the path under **"also changed"**, writes no conflict side, and `mochi conflicts`
then says "nothing to resolve". The bytes are in no file on the machine.

```
$ tools/fuzz/regress/refresh_drops_edit_on_removed_path.sh
refresh exit=0
  | note: refresh lands a merge change if main has multiple heads, then moves your workspace while keeping its edits.
  | workspace b moved from change 1 to change 2, keeping its edits
  | also changed: p.txt
b/p.txt after refresh: <the file is gone>
conflict sides: <none>
  conflicts: nothing to resolve
REPRODUCED: refresh exited 0 saying "keeping its edits" and B-KEEP-ME is in no file anywhere
```

The fixture is six lines of workflow: two workspaces on change 1; one `rm p.txt` and
lands it; the other writes `B-KEEP-ME` into `p.txt` and refreshes.

**Scope, measured, one case per row.** `B-KEEP-ME` is the workspace's unlanded bytes:

| main did | the workspace did | then | exit | the bytes |
| --- | --- | --- | ---: | --- |
| removed `p.txt` | edited `p.txt` | `refresh` | 0 | **LOST** |
| removed `p.txt` | edited `p.txt` | **`land`** | 3 | **kept** |
| removed `p.txt` | wrote a file at `p.txt` | `refresh` | 0 | **LOST** |
| renamed `p.txt`→`q.txt` | edited `p.txt` | `refresh` | 0 | **LOST** |
| edited `p.txt` | removed `p.txt` | `refresh` | 0 | kept (nothing to keep) |
| edited `p.txt` | edited `p.txt` | `refresh` | 3 | kept — *refuses*: "your edits conflict with main in p.txt" |

So the modify/modify case refuses properly and the modify/**delete** case does not, and
`land` already has exactly the guard `refresh` is missing:

```
dropped: your edits to p.txt are in no file on main: another landing removed or
re-created it without them; they are open as F4 (mochi conflicts)
```

That is the C27-R-open-why machinery, on the land path, saying precisely the right
thing. `refresh` has none of it.

**Where.** `spec/Mochi/Foot/RefreshResult.lean:276-294` `stateResult`, the no-conflict
branch:

```lean
  let W := Agent.viewFilesAny st2 st2.headView
  ...
  let ch := Agent.changedPaths oldV newV
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)      -- printed as "also changed"
  ...
  syncActs dir inp.files W ++
  [safeWrite (baseFile dir) (Base.change h).render.toUTF8.toList] ++ ...
```

`W` is the new main's view. `syncActs dir inp.files W` makes the workspace directory
equal `W` at every path `W` and `inp.files` disagree about, and `W` has no entry at all
for a path main removed — so the workspace's file goes. The conflict gate above it
(`if !r.conflicts.isEmpty`) is driven by the planner's `Report`, which sees the
workspace's *reads*; a path the workspace edited but did not declare, and which main
removed, reaches neither `r.conflicts` nor `shown` — only `others`, which is printed and
then overwritten.

**Why this is the serious one.** `refresh` is what every agent is told to run: the
mochi-fleet notes say to run it on a stale report, and the client's own flagged-land
reply says "next: mochi refresh b before resolving". An agent that edits a file, finds
its landing stale or conflicted, and does what both the notes and the reply tell it to
do, loses any edit at a path another landing removed — with a reply that says its edits
were kept and an exit code of 0. Nothing in the store records the bytes, because they
were never submitted. There is no recovery short of the agent's own terminal history.

**For whoever fixes it:** the two candidate shapes are (a) `refresh` refuses, as it
already does for modify/modify — `r.conflicts` would have to include a path the
workspace changed that `W` does not have; or (b) `refresh` keeps the file and opens the
same dropped item `land` opens. The second matches what `land` does today and what the
reply's "keeping its edits" already promises. Either way the property to state is the
one this harness checks: a `refresh` that exits 0 leaves every byte that was in the
workspace in the workspace, on main, or in a side.

### 1. A `refresh` that refuses has already appended a merge change to main — and the model has a theorem that says it did not

**Confirmed, shrunk, two standalone reproductions, mechanism localised. Not fixed (the
lead routes core bugs).**

`mochi refresh WS` prints its refusal and exits 1 or 4, and `.mochi/objects` and
`.mochi/log` have grown. Both reproductions are twelve-line fixtures:

```
$ tools/fuzz/regress/refresh_refusal_lands.sh
refresh exit=1
  | note: refresh lands a merge change if main has multiple heads, then moves your workspace while keeping its edits.
  | refresh refused: since your last landing you read g.txt, which main has changed; land first (mochi land), then refresh
  | change 4 landed
objects 183 -> 213 B, log 162 -> 216 B
REPRODUCED: a refusal (exit 1) appended to the store

$ tools/fuzz/regress/refresh_open_writes.sh
refresh exit=4
  | note: refresh lands a merge change if main has multiple heads, then moves your workspace while keeping its edits.
  | refresh refused: main has open conflicts that are not from your edits (F1 f.txt), so there is no single
  |   main to move the workspace onto. ... your workspace is unchanged
  | change 4 landed
objects 233 -> 263 B, log 162 -> 216 B
REPRODUCED: exit 4 with "your workspace is unchanged" appended to the store
```

**Where.** `spec/Mochi/Impl/Agent/Cli.lean:2544` `refreshActs`, the multi-head branch:

```lean
    | _ =>
      let a1 := Fast.run (.mergeHeads (wsId ws) "merge heads") o l []
      ...
      | .ok st1 => noOut json a1 ++ refreshOn inp json ws d1.objs d1.log st1 n (st1.nextChange - 1)
```

`a1` is the merge append. It is in the batch before `refreshOn` is reached and stays
there whatever `refreshOn` answers — and `refreshOn` has five `failA` paths (exit 1)
and one `refuseOpen` path (exit 4). With a single head (`| [h] =>`) the same refusals
append nothing, which pins the mechanism exactly:
`tools/fuzz/regress/` and the single-head control in this file's evidence.

**Why it is more than a reply/effect mismatch.** The exit-4 half has a theorem.
`spec/Mochi/Impl/Agent/CliProof.lean:561` `refresh_open` proves:

> **`refresh` onto a `main` with an open conflict, of a workspace with edits, refuses
> and writes nothing.** ... every action only prints: no workspace file, no base, no
> event, no store write.

The theorem is true. The command is not, because the theorem's subject is `refreshOn`
and the command is `refreshActs`, which prepends an append the theorem never sees. The
reply's own prose ("your workspace is unchanged") is what the theorem licenses, and the
command does not honour it. This is C27-R-bug-audit's S1
(`refusal_has_no_effect`) failing in the real binary, with the added twist that the
existing proof of the inner function reads as if S1 already held for this command.

**Why it matters, concretely.** An agent that reads "refresh refused … your workspace
is unchanged" and exit 1 or 4 concludes nothing happened and retries or goes another
way. In fact main has a new change and its frontier has moved, which every other
agent's next `land` is planned against. No bytes are lost by it — P3 and P5 held
throughout — so this is a wrong promise, not lost work.

**For whoever fixes it:** the shape of the fix is the same question the audit asked
about S1 — either `refreshActs` must not commit `a1` until `refreshOn` has agreed, or
S1 has to be stated and proved at `refreshActs` (and `runAOn`'s `.refresh` branch)
rather than at `refreshOn`. The second is the one that would have caught it.

### 2. `mochi log` prints a different format, and a different order, locally and over `--remote`

**Minor; evidence below; it broke this harness, so it will break others.** On a store
that is byte-identical on both sides:

```
=== local (in a full clone) ===        === remote (same store, over mochid) ===
change 1 deps [] by setup  (3 edits)       2 alice          an edit to g
change 2 deps [1] by alice an edit to g (1 edits)    1 setup
```

Oldest-first with deps and edit counts locally; newest-first without them remotely.
`tools/remote_test.sh`'s discipline is that the same command prints the same thing
locally and remotely, and `log` is outside that set (it is in the "five with
`--remote`" group), so this is not a broken test — but the fleet notes tell agents
`mochi log` answers the same question either way, and a script that parses it only
works on one side. Mine parsed the remote form and silently failed to find changes in
the local form, which produced two false P5 alarms before I fixed the harness.

### 3. `workspace new --from WS` reports the base's file count, not what it wrote

**Cosmetic.** `workspace w2c at ws/w2c with 6 files (base: 6)` followed by `carried 4
changed or added and 0 removed path(s) from w1e into w2c`, with 7 files on disk. The
second line makes it recoverable, so the harness now adds them up rather than
complaining; noting it because the first line reads as a count of what is there.

### 4. Bug 4 of C27-R-bug-audit does NOT reproduce as a reply/effect mismatch at base 1292

Worth recording because I went looking for it and found the opposite, which changes what
`flagged_reply_writes_sides` has to be stated against. I added a check of
C27-R-bug-audit's S3 shape — every workspace path a reply names must exist — and it
fired on flagged landings until I read the wording. A flagged land says:

```
next: mochi refresh w1b before resolving. Conflicting sides will be in
ws/w1b/.mochi/conflicts/; refresh also saves your current file as *.workspace-N.
```

Future tense, and conditional on the refresh it tells you to run first. So the land is
not telling an agent to read a file that is not there; it is telling it to refresh.
`mochi conflicts` prints the same sentence with a literal `NAME` placeholder. The one
command that says sides *are* saved — `refresh`, "conflict sides saved in
ws/X/.mochi/conflicts/" — had written them every time.

So the harness's rule is now: only a past-tense claim is a claim, and under that rule
there were no violations in any run. What remains true of bug 4 is the structural half:
a flagged land still writes no side *files*, and carries the sides as diffs in its
`--json` reply instead; an agent that wants files must refresh. That is a design, not a
mismatch, and `flagged_reply_writes_sides` as stated in C27-R-bug-audit (`∃ bytes,
safeWrite (underDir (wsDir ws) (sidePath f p)) ∈ runAOn cmd ...`) would be **false of
the current client** — it should be restated over `refresh`, or over the reply's
structured fields, which is the reshaping the audit's S3 section already proposes.

## What held, and is worth saying out loud

Every one of these was driven and every one passed all five properties:

* **A full disk during a land.** 13 lands with the store's file system at **0 B free**
  and a 1–4 MB append to make: every one answered
  `the change could not be made durable on the server; nothing was changed`, exit 1,
  with `.mochi/objects`, `.mochi/log` and `.mochi/events.jsonl` byte-identical, the
  store still loading, and every earlier acknowledged change still in the log.
* **mochid SIGKILLed partway through a land**, then restarted: the store loaded every
  time and no acknowledged change was lost.
* **A stale `.mochi/lock`** holding a dead PID, planted server-side and clone-side,
  and planted while mochid was down and then started on top of it: mochid started, the
  store loaded, commands answered.
* **Two users landing at the same instant**, repeatedly.
* **Clones stayed byte-prefixes of the server's store** across pulls, killed pulls and
  concurrent landings, in every run.
* **No lost user bytes from any fault.** Every byte loss found (finding 0) came from
  ordinary workflow, not from a fault: not one token went missing because of a killed
  client, a killed daemon, a full disk, a stale lock or two simultaneous landings.

I would not call the first of these proved, and it is a tmpfs rather than a disk, but
it is the trusted shell doing on a full file system exactly what its own protocol says.

## Numbers

241 seeds, **14,670 steps**, 2 to 4 users per run, all on `mochi`
`a1f7cd82d9341bd92a7c9b4b407e9d7402408da056817a05518ef8df541bbf78` and `mochid`
`f2c86705d6ac4834a800fb173d99942341c1370801ab284a7d3ce86374a4b4b6`, built at base 1292.

| op | n | | op | n | | fault | n |
| --- | ---: | --- | --- | ---: | --- | --- | ---: |
| `edit` | 2,301 | | `show` | 452 | | `stale_lock` | 563 |
| `resolve` | 1,646 | | `pull` | 425 | | `lock_while_down` | 423 |
| `workspace new` | 1,636 | | `status` | 386 | | `kill_daemon` | 393 |
| `land` | 1,554 | | `diff` | 373 | | `kill_land` | 365 |
| `refresh` | 756 | | `workspace rm` | 42 | | `fsize_land` | 196 |
| `conflicts` | 683 | | `fetch-history` | 28 | | `kill_pull` | 166 |
| `clone` | 464 | | `log` | 464 | | `fill_disk` (0 B free) | 38 |
| `.mochi/reads` | 606 | | | | | `concurrent` landings | 710 |

Findings in those runs: **3 independent instances of finding 0** (lost bytes, seeds 561,
1012 and 1032), **31 of finding 1** (a refused refresh that appended). Everything else
passed.

`coord/C27-R-fuzz-evidence.json` has the machine-readable version, including the full
scope matrix for finding 0.

## Next

In order, and none of them started:

1. Hold finding 0's regression as a gate. It fails today; it is the one that says
   whether a fix is a fix.
2. Widen the generator where it is thin: `workspace rm` (42 of 14,670 steps),
   `fetch-history` (28), `claim`/`release`, `--from` workspaces, unicode and long paths,
   and a path that is a directory on one side and a file on the other.
3. A second shape of fault the brief asks for and this does not do: power loss rather
   than SIGKILL — the page cache survives a `kill -9`, so the store protocol's fsync
   discipline is not under test here. `tools/crash_check.py` covers it in the model;
   covering it on the real binaries needs a device that can drop writes.
4. Run it against the published binaries as well as a locally built pair, once a client
   that runs on NixOS is published (C27-R-client-upgrade-nixos).
