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

(Widened on the lead's follow-up after findings 0 and 1 were routed; see
"Second pass" below for what the widening covers and what it found.)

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

# ======== Second pass: the four directions the lead asked for ========
(fuzz, 2026-12-14, after findings 0 and 1 went to itemsc)

Four widenings, all in and all exercised. **No new lost-bytes finding and no
store that will not load.** The two findings already on the board are the only
ones so far.

### 1. Bigger stores

`mochifuzz.py --seed-changes N` lands N changes locally over 40 files before mochid
starts. 400 changes over 40 files costs ~7 s to build and the store is 260 kB; a
40-step run on it takes ~4m45s against ~15 s on the small fixture, which is the price
of reading a bigger store once per step. Running at `--seed-changes 400`.

This is still four orders of magnitude from production's 1,150 landings and 290 MB of
objects. It is the shape, not the scale: C27-R-client-ux and C31-G7 own the scale.

### 2. Unicode and long paths

The fixture now carries, and the generator edits, renames and deletes:
`héllo.txt`, `日本語/ファイル.txt`, `emoji-🎲.txt`, `with space.txt`, a 184-byte
name, a seven-deep path, and **`f.txt~F1`** — which is deliberately the spelling the
conflict machinery uses for a second entry at one path (`NAME~F<inode>`), to see
whether a real file of that name is ever confused with a conflict side. It is not,
so far. All of them land, show, diff, conflict and resolve.

One harness lesson worth recording for anyone else parsing Mochi output: `mochi diff`
headers are `diff --mochi a/PATH b/PATH`, so a path containing a space cannot be
parsed with `\S+` — the fix is `^diff --mochi a/(.*) b/\1$`. My first widened sweep
reported a `diff`/`status` disagreement at `with space.txt` that was mine, not
Mochi's.

### 3. claim / release / obligations

`mochi obligations` is computed from the **text** of `.lean` files on main
(`QueueBytes.queueLean` → `obligations (textFacts (readLeanFiles …))`), so the fixture
now has a `D.lean` of `sorry`s and a `sorry_edit` operation that proves one away, adds
some, or renames one — the queue moves while agents claim from it. New operations:
`obligations`, `claim`, `release` (15% of them with a bogus id), and **`claim_race`**:
two users claim the same obligation from separate processes at the same instant.

The property checked: a claim or release that exits 0 is the holder `obligations`
reports; one that refuses left the holder exactly as it was; and of two simultaneous
claims from different workspaces at most one may exit 0, and the holder must be its
workspace. 65 claims, 33 releases and 59 races so far: **no violation**.

Worth knowing, not a bug: **the holder an obligation records is the workspace id, not
the agent name** (`claim one@… --workspace a` → `"holder":"a"`). Workspace names are
only unique within a user's directory, so two agents who both call their workspace
`w1c` are the same holder as far as the queue is concerned, and the second claim is
idempotent rather than refused. The fleet's one-workspace-per-agent-named-after-the-agent
convention makes that safe; it is worth a line in the notes rather than a change.

Also noticed while reading for this: `Cli.noteWith` (`Cli.lean:2120`), which lands
claim and release, has the same `noOut json a1 ++ failA json …` shape as the
`refreshActs` of finding 1 — the merge-heads change is appended before the
"internal error: {ob} is not {kind}ed after landing" check can refuse. There the
append **is** the effect, so it is only a problem on that internal-error path, which I
have not been able to reach. Flagging it because it is the same pattern and whoever
fixes finding 1 should look at it.

### 4. mogi and the forge over HTTP

**The forge** is now a per-step differential inside `mochifuzz.py`: for a random
subset of `changes`, `files`, `conflicts`, `tree`, `histories`, `raws`, `bundle`,
`change/1` and `search/fuzz`, `GET URL/api/forge/Q` must be byte-identical to
`mochi forge Q` run on a private copy of the server's store; a query the store cannot
answer must be an error status rather than a 200 with null (C27-R-forge-files-null's
shape); an unknown query must not be 200; and `GET /api/forge/raw/PATH` must be the
file's bytes. 192 forge steps, **no violation**.

**mogi** has its own harness, `tools/fuzz/mogifuzz.py`, because it is the other way
bytes get into a store. It generates random git histories — writes, appends,
deletions, renames, empty files, binary files, unicode and long names, real merge
commits, and a path that swaps between being a file and being a directory — and then
checks three properties:

* **M1 round-trip:** `mogi import --history --check` exports every Mochi tree back to
  git objects and compares hashes.
* **M2 store-loads:** `mogi import --history --mochi` leaves a store `mochi log` reads,
  with one change per commit along first parents.
* **M3 tree-equal:** `mochi show PATH` in that store is byte-for-byte
  `git show HEAD:PATH`, for every path, with no path extra or missing.

**99 seeds** (8 to 40 commits each, including every run at `--window 3` so the
windowed import path is taken): all three properties held in every one.

### Running totals after the second pass

Small-store sweeps are still running and will keep adding seeds. At the time of
writing: 241 seeds / 14,670 steps in the first pass, plus 59 seeds / 2,959 steps with
the widened generator, plus 99 mogi seeds. Findings: still only the two on the board.

### 5. `mochi workspace rm` discards unlanded edits silently, and `gc` does not

**Confirmed, standalone reproduction, on the board as C27-R-wsrm-unlanded
(`state: decide`). A targeted probe, not a sweep finding.**

```
$ tools/fuzz/regress/wsrm_discards_unlanded.sh
  status: rmme: on change 1, 1 changed, 0 added, 0 removed
  status:   M g.txt
workspace rm exit=0
  | removed workspace rmme
REPRODUCED: exit 0 removed a workspace with unlanded edits and said nothing about them
```

`mochi workspace status` run the instant before names the unlanded path, so the
command has the information and does not use it: `.wsRm` is
`[.rmtree (wsDir n), ...]` after a name check and a "no workspace N" check
(`spec/Mochi/Impl/Agent/Cli.lean:2632-2637`) and never looks at the files.

This is weaker than finding 0 — the user asked for a removal, not for their edits to
be kept — and I would not have filed it on taste alone. It is a finding because
**Mochi has already decided this question in the command next door**:
`mochi workspace gc` (`docs/disk.md` §3, `spec/Mochi/Shell/Disk.lean:13-19`) removes a
*clean* workspace by itself, but one with "edits not on main" only loses its build
outputs; removing it takes an explicit `--discard-unlanded`, and without it gc prints
`kept (edits not on main, idle N days; land them, or --discard-unlanded)`. And gc calls
`workspace rm` for the clean case — so the guard lives in the caller, not in the
command that does the deleting.

The regression is deliberately agnostic about the fix: it passes if `rm` either
refuses or names what it destroyed.

### Two routes that are NOT lost bytes, checked on purpose

* `workspace new --base head --from WS`, where `WS` holds an edit at a path main has
  since removed: the edit **is** carried into the new workspace
  (`carried 1 changed or added … from src1 into dst`), and is in both workspaces
  afterwards. Not the finding-0 mechanism.
* `refresh` where main edited a path and the workspace deleted it: the workspace's
  deletion stands and nothing is lost.

### 6. The Lean text gate: local and remote disagree, the gate is over the workspace, and P6's obligation queue cannot be filled

**Confirmed, standalone reproduction, on the board as C27-R-textgate-scope
(`state: decide`). Found the hard way — see "What the clean sweep was hiding" below.**

```
$ tools/fuzz/regress/textgate_local_vs_remote.sh
local  exit=0
  | change 2 submitted / change 2 landed / flags: clean
remote exit=1
  | refused: Lean text gate: D.lean contains a token forbidden by tools/no_sorry_text.py
obligations, locally:
  | one@9c002d632d37190c  D.lean:1  unclaimed
remote land of an unrelated edit, exit=1
  | refused: Lean text gate: D.lean contains a token forbidden by tools/no_sorry_text.py
REPRODUCED: the same land exits 0 locally and 1 over --remote
REPRODUCED: a landing of g.txt was refused for D.lean, which it does not touch
```

One mechanism — `spec/Mochi/Remote/TextGate.lean`:

```lean
def finding : Req → Option Finding
  | .agent cmd inp => if checked cmd then filesFinding inp.files else none
  | _ => none
```

`checked` is true for `.land` and `.resolve`; `inp.files` is the **whole workspace**.
Three consequences:

1. **Local and remote disagree** on the same workspace and the same bytes. The gate is
   in `Mochi.Remote` only, so the local CLI has none. `tools/remote_test.sh`'s stated
   discipline is that the same workflow prints the same output and exits with the same
   codes locally and remotely; it holds only because remote_test never drives a
   `sorry`-bearing land through `both`.
2. **The gate is over the workspace, not the change.** A landing that edits only
   `g.txt` is refused for `D.lean` sitting beside it, and the reply names `D.lean`
   without saying the change did not touch it. A store whose main already carries a
   forbidden token is therefore permanently unlandable by anyone.
3. **P6 cannot be satisfied through the server.** `docs/design.md` P6: *"A change may
   land with `sorry`s. Each one is a tracked obligation … that the forge queues for
   prover agents … Landing the proof closes the obligation."* Over `--remote` no such
   change can land, so on a served store the obligation queue can never become
   non-empty and `claim`/`release` have nothing to claim. The queue only has entries
   if the store was seeded outside the remote path — which is what this harness does,
   with a local `mochi snapshot`.

Which of the three is intended is Kiran's call, not mine: her rule is that main carries
no `sorry` text, and a server that enforces it is the point of the gate. As it stands,
though, the docs promise a claimable queue the production path cannot fill, and two
commands Mochi otherwise proves equal give different answers.

## What the clean sweep was hiding, and the coverage counters that now prevent it

The first widened sweep reported **160 seeds, 9,600 steps, 0 failures** and it was
close to worthless. The fixture I had just added carried `D.lean` with its `sorry`s, so
finding 6 refused **every one of 1,048 land attempts** — no landing, therefore no
staleness, no conflict, no resolve, and none of the byte-loss shapes. Measured against
the first pass, which on the same number of lands had 1,466 clean, 798 stale and 155
conflicted landings, the widened sweep had **zero of any flag**. A green sweep had
stopped testing the thing it exists to test, and nothing in the output said so.

Two changes, both landed:

* **The obligation fixture is now opt-in** (`--obligations`), and its help text says
  that in that mode nothing lands, so it must be run as its own sweep and never as the
  only sweep.
* **Every run now records which outcomes it reached** — flagged landings and their
  flags, refresh exits, `also changed:` replies (the finding-0 shape), resolve exits —
  and `summarise.py` prints them. A sweep that stops reaching conflicts is now visible
  in its own report instead of looking clean.

A second dilution, smaller and also real: widening the path set from 7 to 17 spread the
edits so thin that two users rarely touched the same file. The generator now draws
three edits in four from a hot set of four paths. With both fixes a 10-seed check
reaches flagged landings, `refresh` exits 3 and 4, `refresh_also_changed`, resolves,
and finding 1 again.

### A second self-inflicted coverage bug, found by looking for the first

While working out why the widened sweep was green, I checked the bigger-store sweep too
and found a different hole: **`--seed-changes` was replacing the fixture rather than
extending it.** `mochi snapshot DIR` snapshots `DIR` as the *whole* tree, and the seeding
staged only its own `s0..s39.txt`, so 400 seeded changes left main holding 40 bland text
files and none of the unicode, long, empty, binary or `~F` paths the fixture exists for.
That sweep's landings were clean rather than refused, so even the new outcome counters
would not have flagged it.

The fix for the class, not the instance: **`build()` now asserts that main really holds
the fixture it was built from** (`check_fixture`, one `mochi show`), and the seeding
stages the fixture alongside its own files. Two green sweeps had happened because the
fixture had stopped being the fixture — once refused away by the text gate, once
overwritten by the seeding — and nothing in either run said so. A harness that generates
its own world needs a check that the world is the one it meant to build.

### How the sweeps are split now

| sweep | fixture | what it is for |
| --- | --- | --- |
| normal | the full path set, no `.lean` | the landing workflow: conflicts, staleness, resolve, refresh, the byte-loss shapes |
| `--seed-changes 400` | the same, plus 40 seeded files, 400 extra changes | the same on a store with history |
| `--obligations` | adds `D.lean` of `sorry`s | the obligation queue only: `obligations`, `claim`, `release`, races. **Nothing lands in this mode** (finding 6), and the flag's help says so. |
| `diskfull.sh` | the normal one, on a 256 MB tmpfs | real ENOSPC during a land |
| `mogifuzz.py` | random git histories | `mogi import` round-trip, store-loads, tree-equal |

The `--obligations` sweep's first run: 12 seeds, 600 steps, 32 `obligations`, 14 claims,
13 releases, 13 races, **no violation** — and, as the help warns, no flagged landing,
because nothing can land with `D.lean` present.

# ======== Third pass: the sweeps against head, after 0 and 1 were fixed ========
(fuzz, 2026-12-14, on the lead's correction)

My first two passes built `mochi` and `mochid` at **base 1292**, so every sweep was
testing the code *before* finding 0 was fixed (1335, deployed 1341) and finding 1 was
fixed (1356, 1365). The five finding-0 hits in the 200-seed sweep were hits on a bug
that no longer existed. Rebuilt at head **1371**:

```
mochi   104045057a69b0cbb4f5cde8794b8870310e3f51e4755750984f73d7082c0dc3
mochid  486febb5e6c3ee0d035178ff782ebecea772330ee30db1a4c3b74a3f1096f957
```

**The regression gate confirms both fixes**, and it is now somebody else's gate rather
than my scripts run by hand — `tools/fuzz/regress/run_all.sh` arrived on main while I
was working, with `known-failing.tsv` as the allowlist:

```
PASS: refresh_drops_edit_on_removed_path.sh
PASS: refresh_open_writes.sh
PASS: refresh_refusal_lands.sh
still failing as expected: textgate_local_vs_remote.sh (C27-R-textgate-scope)
still failing as expected: wsrm_discards_unlanded.sh (C27-R-wsrm-unlanded)
fuzz regressions: 3 passed, 2 still failing as expected, 0 failed
```

Sweeps restarted against head with **no `--allow`**, so a finding-0 or finding-1 hit is
a red failure rather than a note.

## A false alarm I chased down before raising it

The first head sweep hit `P5-acked-durable` at seed 30004: *"change 2 was acknowledged
as landed and is no longer in the server's log"*. That reads like lost acknowledged
work, which is one of the two things I am to report at once — so I checked it before
saying anything, and it was mine.

The log-parity change that landed in the same window (C27-R-log-parity) makes the local
`mochi log` the remote one, **which lists the 20 most recent changes unless asked for
more**. My P5 check read that listing and called everything below the top 20 lost. On
the store the check complained about:

```
default log lines: 20      log -n 1000 lines: 22
    2 u1             fuzz concurrent step 14      <- present
    1 setup                                       <- present
mochi show --at 2  ->  lists its files
```

Change 2 was never anywhere but in the store. Every log query in the harness now passes
`-n`, and seed 30004 passes. Worth recording for two reasons: it is the **third** time a
product change has quietly disarmed one of my checks (after the Lean text gate and the
seeding that replaced the fixture), and it is the reason this file now insists that a
green sweep means nothing without its coverage counters. It is also, incidentally, my
finding 2 from the first pass being fixed: local and remote `log` agree now.

### 7. LOST USER BYTES, still open on head: `refresh` discards an edit at a path main removed and then RE-CREATED

**Confirmed on head binaries (base 1371) after 1335 fixed the removed half. Shrunk from
52 ops to 8, reproduced standalone, in the gate's allowlist as
C27-R-refresh-drops-edit-recreated (`state: decide`).**

The other half of the same sentence as finding 0. main removes a path and then
re-creates it; a workspace holding an unlanded edit to the original loses it:

```
$ tools/fuzz/regress/refresh_drops_edit_on_recreated_path.sh
refresh exit=0
  | workspace b moved from change 1 to change 3, keeping its edits
  | also changed: f.txt
b/f.txt after refresh: f-again
conflict sides: <none>
REPRODUCED: refresh exited 0 saying "keeping its edits" and B-KEEP-ME is in no file anywhere
```

**Why this half escapes the gate the modify/modify case hits.** The re-created file is a
**new key**, not the one the workspace's base holds, so nothing relates the workspace's
edit to main's file. The path reaches neither `r.conflicts` nor `shown`, only `others`
— printed as "also changed" — and `syncActs dir inp.files (viewFilesAny st2
st2.headView)` then writes main's version over it. Three hand fixtures do **not**
reproduce it and correctly refuse with exit 3 (main edits the path ordinarily; the base
landed by another agent; the merged-head view), so **the re-creation is the
discriminator, not the staleness**.

**The statement to fix it against already exists**, on the landing path: `land` guards
both halves and says so in as many words — *"dropped: your edits to p.txt are in no file
on main: another landing removed **or re-created** it without them; they are open as F4
(mochi conflicts)"*.

### 8. BUG: `workspace new NAME` silently adopts another agent's live workspace

**On the board as C27-R-wsnew-adopts-id (`state: decide`, the lead's ruling that this is
a bug rather than the question I first filed it as).**

`.wsNew` refuses only when the **calling directory** already holds that workspace
(`if !inp.files.isEmpty || !inp.base.isEmpty then failA … already exists`), so a second
client in a fresh clone can `mochi workspace new w1b --base N` for a name another agent
is already working in and get its own checkout of the same server-side id. The two then
diverge, and the second agent's `refresh` syncs the first agent's unlanded edits away —
correctly from the server's point of view, since the server thinks the workspace is at
the change the other client landed.

Found while withdrawing a false second instance of finding 7: disk-full seed 42009 looks
identical to it but had u3 and u1 both create `w1b`. Done-when, from the lead:
`workspace new NAME` refuses when NAME exists on the server with a different holder,
unless an explicit `--adopt` or `--from` is given. My generator no longer creates the
collision — workspace names are now unique per user and per step.

### 9. The churn arm, and why finding 7 is worse than I filed it

The lead asked for an arm aimed at the family both refresh byte-loss findings came
from. `mochifuzz.py --churn` makes it the dominant operation: one agent holds an
**unlanded** edit at a path while another agent replaces the file at that path and lands
it, in four shapes — `remove_recreate`, `remove_recreate_same`, `rename_back` (away to
another name and back) and `rename_cycle` (away to a temporary name and back). Then the
holder does what the notes and the replies tell it to do, and refreshes.

**It reproduces the loss in 6 of 6 seeds, as early as step 7**, across
`remove_recreate`, `rename_back` and `rename_cycle` — so a fix now has a fast signal
instead of a 52-step trace.

It also showed that the family is not "delete then re-create". It is **anything that
puts a new key at the path**, and two of the three routes give the user *nothing to
check*. One case each, head binaries, all exit 0, all lost:

| what main did | the reply | the bytes |
| --- | --- | --- |
| remove, re-create with **new** bytes | `also changed: f.txt` | **LOST** |
| remove, re-create as a **binary** | `also changed: f.txt` | **LOST** |
| remove, re-create with **the same** bytes | names nothing | **LOST** |
| rename away and back | names nothing | **LOST** |
| file → **directory** → file | names nothing | **LOST** |
| rename changing only the **case** and back | names nothing | **LOST** |

Six routes, one case each, every one exit 0, every one lost, and **four of the six name
nothing**. The rule turns out to be the worst possible one for a user: the reply names
the path only when main's bytes there differ from the workspace's base, so the four
routes that put main back where it started — exactly the ones nobody would suspect — are
the silent ones. A case-only rename of `README.md` and back silently destroys another
agent's unlanded edit to it.

In the two silent routes main's bytes at the path are identical to the workspace's base,
so the path is not in `changedPaths` and never reaches `others`; the whole reply is

```
workspace b moved from change 1 to change 3, keeping its edits
```

**This breaks half of the interim fleet mitigation.** "Check any edited path listed
under `also changed` after every refresh" cannot cover a reply that lists nothing. The
`cp -a ws/NAME /tmp/NAME.bak` half is the half that works, and it is the only half that
covers these two routes. A second regression,
`tools/fuzz/regress/refresh_drops_edit_silently_on_rename_back.sh`, asserts both the
loss and the silence.

### 10. `land_ok`: the counter that would have caught all three toothless sweeps

The `--obligations` sweep on head reported **120 seeds, 7,200 steps, 0 failing seeds**,
and it would be easy to read that as "the obligation queue and everything around it is
fine on head". It is not what it means. In that mode the Lean text gate (finding 6)
refuses every land and resolve, so **every one of the 132 landing attempts in the first
twenty seeds was refused** — main never moved, and the 168 churn operations the same
sweep generated had nothing to overwrite. The zero says the queue is fine; it says
nothing whatever about the workflow.

That is the third time a sweep has been quietly disarmed, after the text gate itself and
the bigger-store seeding that replaced the fixture. Each time the evidence was in the
run and nobody was looking at it, so the counters now carry it:

| mode | `outcomes reached` |
| --- | --- |
| `--obligations` | `land_refused_text_gate: 15` — **and no `land_ok` at all** |
| normal | `land_ok: 9` |

**`land_ok` is the number to read before believing a green sweep.** A run with none of
it has not exercised landing, conflicts, staleness, resolve, or any byte-loss shape,
whatever else its op mix says.

What the obligations sweep *does* establish, and it is a real result: **179 claims, 130
simultaneous claim races and 104 releases on head with no violation** — those commands
are not gated, so that part of the run was real.

### 11. Splitting the tag, so the open bug can be allowed without hiding the fixed one

Sweep P on head: **400 seeds, 153 pass, 247 fail, none untagged** — no new mechanism.
But the median failing seed died at **step 27 of 90**, so the open family was eating
about seventy per cent of every run's planned steps, and the deep states were never
reached. A known open bug that fires early is a coverage problem as much as a finding.

The obvious fix — allow the family so runs continue — is a trap, because a regression of
the *fixed* half (C27-R-refresh-drops-edit, main removing a path) would carry the same
tag and be allowed through silently. So the harness now records `del`/`new` per path
**from the actual file-system effect** and splits them:

* a `new` after a `del` — the path was **re-created** — is the open family, tagged
  `[known family: C27-R-refresh-drops-edit-recreated …]` and safe to allow;
* a path whose last event is a `del` — **removed only** — is tagged
  `[REGRESSION? a removed-only path, which C27-R-refresh-drops-edit (1335) fixed]`
  and is never allowed.

With `--allow 'known family: C27-R-refresh-drops-edit-recreated'` the churn seeds now run
to completion (35 of 35 steps, 10–16 allowed hits each) and reach real work again:
`land_ok: 32`, flagged landings, `flag_conflicted`, resolves, `refresh_also_changed`.
Before the split, allowing anything risked masking 1335; after it, the sweeps explore
past the open bug while a regression of either fixed half stays red.

# ======== Verdict on 1521: all six routes clean ========
(fuzz, 2026-12-15, on the lead's request after itemsc's fix deployed as 1432/1518)

Rebuilt at head **1521**: `mochi 0ae710a7700b1597…`, `mochid c3194bf5cc3f2193…`.

**All six routes keep the bytes.** One case each, the same hand fixtures that lost them
on 1371, run against 1521:

| what main did | before (1371) | **on 1521** |
| --- | --- | --- |
| remove, re-create with new bytes | LOST | **kept** |
| remove, re-create with the same bytes | LOST | **kept** |
| remove, re-create as a binary | LOST | **kept** |
| rename away and back | LOST | **kept** |
| file → directory → file | LOST | **kept** |
| rename changing only the case and back | LOST | **kept** |

And the gate, with both recreated-family entries removed from `known-failing.tsv` by
itemsc, so they now have to pass:

```
PASS: refresh_drops_edit_on_recreated_path.sh
PASS: refresh_drops_edit_on_removed_path.sh
PASS: refresh_drops_edit_silently_on_rename_back.sh
PASS: refresh_open_writes.sh / refresh_refusal_lands.sh
PASS: wsnew_adopts_id.sh / wsrm_discards_unlanded.sh
still failing as expected: textgate_local_vs_remote.sh (C27-R-textgate-scope)
fuzz regressions: 7 passed, 1 still failing as expected, 0 failed
```

`C27-R-wsnew-adopts-id` and `C27-R-wsrm-unlanded` are fixed too (`WsNewGuard.lean`,
`WsRemove.lean`), so of my filed bugs only C27-R-textgate-scope remains open.

## P3 was over-reporting, and the fix is a distinction rather than a softening

The first churn sweep on 1521 still showed two P3 hits, which would have been an urgent
report. They were mine. Both tokens were **in the store**, in landed changes, retrievable
with `mochi show --at N PATH`, and one was listed as an open dropped-edit item:

```
F38 dropped edits: d/h.txt was removed or re-created by a landing that had not seen
    change 16 …, so their lines are in no file on main. In a workspace on main, put
    them back into d/h.txt …, then mochi resolve F38 --workspace WS
  lines change 16 added:
  + TOK-u2-s34-n8
```

That is the dropped-edit machinery working as designed. P3 searched only main's live
files, workspaces and conflict sides, so bytes parked in a landed change read as lost.

Rather than relax the property, it now **classifies**: when tokens are missing it checks
`.mochi/objects`, and

* **all of them present** → not a failure; counted as `bytes_recoverable_from_history`
  with a note naming the token, the path and the `mochi show --at` route;
* **any of them absent** → a failure, now worded *"in NO STORE AT ALL — not on main, in
  no workspace, in no conflict side and in no landed change"*, which is what finding 0
  and the re-created half actually were.

Both hits pass under the classification and the six route fixtures — which do not use the
property at all, each grepping for its own token — pass independently. One honest gap:
the obvious control, re-running the churn arm against the 1292 binaries to watch the
property still fire, **cannot run**, because those binaries predate `mochi log -n` and
the harness's own log queries fail against them (`P1-store-loads: rc=2`). The evidence
for the verdict is therefore the six independent fixtures and the gate, not that control.

# ======== The two new surfaces (2026-12-15, the lead's follow-up) ========

## 12. A workspace pointed at another project's URL lands its tree into that project

**Found by the new `--projects` arm at seed 130004 on head 1521, reproduced standalone,
on the board as C27-R-cross-project-land (`state: decide`, crit).**

```
workspace .mochi/remote = <project one>
$ mochi workspace status w --json --remote <project TWO>
  {"clean":false,"changed":[],"added":["a.txt","b.txt"],"removed":["p2only.txt"]}
$ mochi land --agent x --intent "wrong project" w --remote <project TWO>
  change 2 submitted / change 2 landed / flags: clean      (exit 0)
project two's main now holds a.txt and b.txt; its own p2only.txt is gone.
```

**No store is read across the boundary**, so this is not the leak the brief imagined —
it is worse in effect. One mistyped or mis-defaulted `--remote` replaces a whole
project's main with another project's content and calls it clean. The client has what it
needs to refuse: the workspace records its project in `.mochi/remote`, and the base
number it carries means a different change in every project, so the mismatch is a
comparison away.

Blast radius, measured rather than assumed: **the mirror guard from C27-R-mirror-guard
would stop this reaching GitHub** — the export drops more than a fifth of the branch's
paths, so `mochi-github-sync` refuses and logs instead of pushing. A backstop, not a fix.

### What the isolation arm checked and found clean

P7, on every step, by substring rather than by trusting the routing:

* project two's store is **byte-identical** across any step that addressed only project
  one (objects, log and events.jsonl);
* **neither store ever contains the other's marker** (`PROJECT-TWO-ONLY-MARK`,
  `TOK-fixture-project-one`);
* project one's changes **never appear in project two's log**;
* a full **clone of project two** holds its files and none of project one's marker.

All clean on 1521. The isolation holds; it is the client-side binding of a workspace to
its project that does not.

## 13. Real-sized diffs

`mochifuzz.py --diff-sizes` makes landing a real diff the dominant operation: 1, 2, 3, 5,
8, 13, 21, 34 and 50 files, at 1, 20 or 200 lines each, with **the outcome counted per
size** so a size-dependent failure arrives with its size attached:

```
big_land_21_files_ok: 3   big_land_50_files_ok: 1   big_land_3_files_exit_1: 1
```

A refused landing of any size is still held to P2 (it must have changed nothing), and a
successful one to P3 and P5. Locally, 21- and 50-file diffs land fine — the lead's
21-file Cove landing hit the *server's* memory cap, which is P2's bug and a scale this
harness does not reproduce; what this arm buys is that the next size-dependent failure
names its own size instead of looking like a generic flake.

### The projects arm had to learn what a filed bug legitimately changes

Allowing C27-R-cross-project-land so the sweeps run past it made the next two P7 checks
fire on its consequences: once a cross-project landing has replaced project two's main
with project one's tree, project two really does not hold `p2only.txt` and its store
really does contain project one's marker. Both are the filed bug's effect, not new ones.

So the arm now tracks `p2_contaminated`, set the moment a cross-project landing changes
project two's store, and after that it keeps the **leakage** checks (project two's marker
must never appear in project one's store; project two's store must still load) while
dropping the **content** checks that the filed bug has already invalidated. The
distinction is the same one the P3 split makes: a known bug may be allowed, but only
exactly as far as its own effect reaches.

With that, 8 seeds of the projects arm reach `project2_land: 11`, `project2_clone: 6`,
`project2_cross_remote: 4`, `project2_show/log/conflicts`, and the only failure left is
C27-R-cross-project-land itself.

## 14. The Cove arm, and the daemon it killed in its first run

`mochifuzz.py --cove --p2-seed <store>` drives the **full workflow against the second
project**: rounds of 2–4 workspaces created, edited (half the rounds colliding on one
path), landed **at the same instant from separate processes**, then each refreshed —
which is what the notes tell an agent to do. With `--p2-seed
.worker/c27-fuzz/cove/store256` the second project **is the imported Cove**: 123 changes,
1,295 files, the 184-byte name, the symlink-turned-file, the deep kitty tree.

Its first run found this, and a standalone fixture reproduces it:

```
$ tools/fuzz/regress/cove_concurrent_land_ooms.sh
a1: error: the remote refused or could not be reached (curl: (52) Empty reply from server)
a2: error: the remote refused or could not be reached (curl: (52) Empty reply from server)
daemon after the two landings: api=000
the store still loads
REPRODUCED: two concurrent landings killed the daemon; it is no longer serving
```

The kill is the kernel's, from the user journal:

```
coveoom-NNN.scope: The kernel OOM killer killed some processes in this unit.
coveoom-NNN.scope: Failed with result 'oom-kill'.  …  4G memory peak.
```

**The arithmetic, from mochid's own ready line on this store:**

```
planning in children, pool 1 (sized: 24 cpus, 4096 MB from cgroup memory.max,
parent 711 MB, 80% of it for planning, 3222 MB per child)
```

The child's budget is 80% of the **whole cgroup** and does not subtract the parent's own
resident footprint, which is ~800 MB here once two workspaces are checked out:
800 + 3,222 = 4,022 MB against a 4,096 MB cap. So the cgroup reaches its limit and the
**kernel kills the daemon**, rather than the planner refusing the work. The same
arithmetic holds at any `memory.max`, so a bigger cap postpones it rather than removing
it.

This is **not** the memory cap P2 owns: the lead's 21-file Cove land was *refused* at the
cap, which is the planner declining work. This is the service dying, and with it every
other agent on that project. No bytes are lost — the store survives and loads.

On the board as **C27-R-cove-concurrent-oom** (crit, `state: decide`), with the fixture
in the gate's allowlist; it skips cleanly when the seed store is absent, since the
imported Cove store is not in the repository.

**The measurement I left open, now done: concurrency is what makes it fatal.** A single
landing on this store is **not** OOM-killed — it ran the full fifteen-minute window and
was stopped by my own timeout, and the only oom-kill in that window belonged to the
regression script's unit (`coveoom-*`), not the single-landing one (`coveconc-*`). One
planning child plus the parent stays inside the cap; two do not, and the pair dies in
26 s. What is **not** measured is whether a single landing ever *completes*: it neither
finished nor was killed in fifteen minutes. That is a question about landing cost on a
1,295-file workspace and belongs with the memory and time work P2 owns, not with this
item.

## K, the big-store arm, on 1521

`--seed-changes 120`, 24 seeds, 1,080 steps, **190 `land_ok`**, churn routes exercised:
**0 failing**. That is the K-class verdict, with landings actually happening.

`--seed-changes 400` (K2) is a ~15-minute-per-seed sweep and is still going; its one
failure so far is a **harness** timeout, a land exceeding the 180 s subprocess limit on a
loaded box, not a product failure. That limit wants raising for big-store sweeps.

## 15. The cross-project matrix on 1578 (production 1575), with no allowance

tests's guard (1574) works: **every write aimed at another project is refused and
project two's store is byte-identical afterwards.** One case each, a workspace made
against project one given project two's `--remote`:

| command | exit | project two | outcome |
| --- | ---: | --- | --- |
| `land` | 1 | unchanged | **refused** by the project guard |
| `refresh` | 1 | unchanged | **refused** (after printing its own note first) |
| `resolve` | 1 | unchanged | **refused** |
| `claim` | 1 | unchanged | **refused** |
| `workspace rm` (and `--discard-unlanded`) | 1 | unchanged | **refused** |
| `workspace status` | 0 | unchanged | **goes through**, prints a confident diff |
| `diff` | 0 | unchanged | **goes through**, prints a confident diff |
| `land` against its own project | 0 | — | works, no regression |

The refusal text is the same for all of them:

```
refused: workspace ws/w belongs to http://127.0.0.1:51292, and this command is aimed at
http://127.0.0.1:51673. Landing a workspace into another project would replace that
project's main with this one's tree. Nothing was changed. Use a workspace made against
the target, or pass --project-override if the two really are the same project reached
two ways.
```

**`workspace status` and `diff` going through is deliberate**, and the code says why:
*"Reads are never refused: inspecting another project is harmless, and `workspace status
--remote` is how this bug was diagnosed in the first place."* The confident diff the lead
saw is that decision showing. It is defensible — but the reply does not say which project
it is comparing against, so the output is indistinguishable from a real one. A line naming
the target would cost nothing and remove the trap; whether that is worth doing is the
owner's call, and it is a UX point rather than a correctness one, since nothing is
written.

### The identity rule underneath it is inert (new item)

The guard is built around a project **identity** — `projectId`, the hash of change 1's
object, with `projectId_stable` proving it never changes and `identity_match_allows`
proving an identity match beats any URL difference. **Neither half is reachable today:**

* `ws/NAME/.mochi/project` is only ever **read**: `grep -rn projectFile` finds the
  definition and `readMark`'s read, and nothing that writes it, so `Mark.project` is
  always `none`;
* `Main.lean:1543` is `ProjectGuard.check cmd url none projectOverride` — the target's
  identity is hardcoded `none`, so `Aim.project` is always `none` too.

So `mismatch` always falls through to the URL comparison, and **the same project reached
through a second URL is refused**: workspace recorded `http://127.0.0.1:51066`, command
aimed at `http://localhost:51066`, refused; `--project-override` then lands it clean. The
documented escape works, but it is a flag that also switches off the real protection.

On the box this will not bite — agents use `https://mochi.kirancodes.me/NAME`
consistently — but an IP, a tunnel or a second hostname hits it. Filed as
**C27-R-project-identity-inert** (not crit: the failure mode is a false refusal that
changes nothing, which is the safe direction). The proofs for the identity rule are
already written and admitted; what is missing is the two lines that record and pass it.

## 16. The modes arm, and what it found before it could run properly

Built against 1591's surface: create, `chmod`, symlink, rename and delete of both kinds,
**two users setting disagreeing modes on one path** and both landing, refresh and resolve
between, with a new check **P8-modes-applied** — every path `WS/.mochi/modes` names must
*be* that on disk, and nothing may be executable or a symlink that the file does not
name, so a bit cannot survive from an earlier checkout or be invented by the shell.

Four seeds ran clean, and the counters said why that meant nothing:

```
mode_on_disk_plain: 249      modes_chmod_exe: 2      modes_make_link: 3
                             (and no mode_on_disk_exe, no mode_on_disk_link at all)
```

**No checkout ever received an executable bit or a symlink.** By hand:

```
before land:     s.sh=755   link -> a.txt
land exit=0      change 2 submitted / change 2 landed
fresh checkout:  s.sh=644   link = <not a symlink>   .mochi/modes = []
```

**`mochi land` does not capture file modes.** Everything 1591 added works — the create
op's mode, the mode-change op, `modeConflict`, the checkout writing `.mochi/modes` for
the shell, `mogi import`/`export` — and `tools/modes_mirror_test.sh` passes. But every
one of those paths is reachable only **from git**: the mirror test drives each case with
`mogi import --mochi`, and its step 3, *"a mode can be DROPPED (chmod -x, landed,
exported)"*, means git committed the chmod and the **import** landed it. Nothing in the
shell reads a mode off a workspace's disk, so a landing has no way to express one.

So the lead's property — *a checkout's exec bits and symlinks match the merged mode
state* — holds **vacuously** for any store built by landing. Filed as
**C27-R-land-drops-modes** (crit) with a fixture in the gate; the arm stays, because once
the client half exists it is the thing that will exercise it, and `--p2-seed` already
points it at an imported store where modes do exist.

`run_all.sh` on 1613: **10 passed, 2 still failing as expected, 0 failed.**

### The second half: an edit is safe, a rename is not

The lead's question was whether Kiran editing a Cove script breaks it. Tested on 1613
against a Cove store **re-imported with the modes-aware `mogi`** — the earlier import
predated 1591 and carried no modes, so testing on it would have proved nothing.

| what an agent does to an imported executable | checkout after landing |
| --- | --- |
| **edits its bytes** | **755 kept**, still named in `.mochi/modes` |
| **renames it** (no edit at all) | **644**, not named |
| **renames the symlink** `terminfo/78` | a plain file holding its target |
| untouched (`benchmark.py`, the other 67) | 755, unaffected |

Baseline recorded so the result is not vacuous: the re-imported store has **69 mode
lines**, `build-terminfo` checks out **755**, `terminfo/78` is a real symlink to `x`. So
import, modes and checkout all work; the rename path specifically drops the mode, and the
count falls 69 → 67.

A rename creates a **new key** at the destination and nothing carries the source's mode
onto it — the same shape as the refresh byte-loss family, losing a mode instead of bytes.
A fix that only turns `chmod` into a mode op will not close this half, so both halves
live in **C27-R-land-drops-modes** and both fixtures are in the gate. The second one
builds its own git repository and **fails loudly if the import did not set the bit**,
rather than passing when there is nothing to lose.

## 17. The project id on 1634: every scenario holds, and the false refusal is gone

tests's store-derived id (1630) closes **C27-R-project-identity-inert**. Four scenarios,
one case each, on head 1634:

```
GET /api/project:  project one = 4185c344290d9dca66126cea5bac21d669e64e5a0d04216404e24c26d5390bb4
                   project two = a343f0768b08d76f8f35cb52b4a008e509107ab2ab8ac1fbcb3dfe6502af39d1
workspace records: project=4185c344...  remote=http://127.0.0.1:55346
```

**A. Every command aimed at the other project refuses, names both ids, changes nothing.**
`land`, `refresh`, `resolve`, `claim`, `workspace status`, `diff` — exit 1, project two's
objects and log byte-identical, and the reply names the workspace's id *and* the
target's. `workspace rm` hits the unlanded-edits guard first; with `--discard-unlanded`
it reaches the project guard and refuses the same way.

**B. An old workspace with no recorded id** (`.mochi/project` removed) still refuses,
through the URL fallback: *"workspace ws/o belongs to http://127.0.0.1:55346, and this
command is aimed at project a343f076…"* — the URL on its own side, the id on the
target's.

**C. `--project-override`** lands into the other project. It does what it says.

**D. The false refusal is gone.** The same project reached at `http://localhost:PORT`
instead of `http://127.0.0.1:PORT` now **lands cleanly** once both sides know the id —
`identity_match_allows` reaching production. On 1578 this was refused and the only escape
was the override.

The arm now asserts the naming permanently: a cross-project refusal whose workspace has a
recorded id must contain that id (`cross_project_refusal_named_the_id`, 7 in the first ten
seeds), falling back to a counted URL-fallback case when there is no id.

### Two of my own bugs found on the way, both the same species

* **Test ordering:** my first matrix ran `--project-override` *before* the second-URL
  case, so the override moved the workspace's base into project two and case D failed
  with "change 2 has not landed" — nothing to do with the guard. Re-run on a fresh
  workspace, it passes.
* **A deliberate deletion counted as lost bytes:** the modes arm's `delete_exe` unlinks
  the file and lands that, and I was asserting its bytes must survive — so P3 reported
  *"in NO STORE AT ALL"* for content the fixture had asked Mochi to drop. `delete_exe`,
  `make_link` and `link_to_file` now retire their tokens the way `apply_edit` already
  retires a deletion. With both fixed: 10 seeds, 0 failing.

## 18. The gate-suite flake is a port collision, not a filesystem race

Reproduced on demand, fixed, gated.

**The mechanism.** `retry_test.sh` took its port from `$$ % 20000` and its *second*
daemon from `PORT + 1`. When anything else already held that number the daemon failed to
bind — and both readiness waits were `for i in $(seq 50); do grep -q ready …; done`
**with no check afterwards**, so the run carried on and the client talked to whatever
else was listening. `workspace new q --base 1` then *succeeded* against a foreign store
with no `D.lean`, and the suite died two lines later:

```
FileNotFoundError: [Errno 2] No such file or directory: 'C2/ws/q/D.lean'
```

which is the reported failure. Reproduced deterministically by pinning the suite's ports
and serving a different store on the second one.

**It also explains the original one-line evidence.** `mochid: objects: mapped (0 MB)` is
the last line of the readiness timeout's *log tail*, which is why the failure looked like
a daemon startup problem. Under a forced collision the fixed suite now ends with exactly
that tail, behind a message that names the real cause.

**The fix.** `tools/remote/free_port.py` asks the kernel for free ports (bind 0, held
until all N are chosen, never returning 7878/7879); `retry_test` uses it for both
daemons and `daemon_crash_test` for its own, which it restarts 7–16 times a run. Both
readiness waits now **fail with how long they waited**. And after readiness each daemon
is checked to be serving *this* suite's store, by comparing the served change count with
the store on disk.

That last check cost me two wrong assertions first: I probed for a known file, and
`show main.py` failed for an honest reason — the suite **deliberately conflicts** that
path, and `show` of a conflicted path errors. The lesson is the one that keeps recurring
here: a check written from an assumption about the fixture, rather than from the fixture,
fails on the fixture's own correct behaviour.

**Gated:** `tools/remote/port_collision_test.sh` occupies the port and requires the suite
to fail with a message naming the port or the store mismatch — a `FileNotFoundError`, or
any unnamed failure, is a regression of the fix.

**Verified:** the gate passes (`port collision: named it`), **12 rounds × 2 suites all
PASS**, `tools/remote_test.sh` still PASS.

**Not claimed closed:** ten other suites take their port the same way — `remote_test`,
`board_land_test`, `refresh_keeps_test`, `disk_test`, `refresh_sides_test`,
`fields_resolve_remote_test`, `resolve_race_test`, `upgrade_test`, `eintr_test`, and one
of my own fixtures. The same collision can hit any of them; `free_port.py` is there for
whoever converts them, and mine are next.

## 19. Every suite on free ports, and four that were already red

All **26** scripts that derived a port from `$$ % 20000` now ask the kernel instead:
sixteen gate suites and ten of my own fixtures. Every *assignment* of a port becomes a
fresh `free_port.py` call, including the derived ones (`board_land_test` reassigned
`PORT=$((PORT + 1))` twice, `fields_resolve_remote_test` once), because a kernel-chosen
port says nothing about `PORT + 1`.

Checked mechanically rather than by eye: for each converted file I fetched main's copy
with `mochi show` and diffed — **26 files changed only in port and guard lines, 0 with
any other change.**

Two mistakes of mine on the way, both caught before landing:

* My first helper path was `$(dirname "$0")/../../tools/remote/free_port.py` from
  `tools/fuzz/regress/` — which resolves to `tools/tools/remote/…`. Worse, **these
  scripts `cd "$T"` before they would have used it**, so a `$0`-relative path would have
  broken even where the spelling was right. Every file now uses the absolute root
  variable it already computes before any `cd` (`$R`, or `$B/../../../..`).

### The four already red

Twelve suites pass repeatedly in the loop. Four fail **every** time on head here:

| suite | failure |
| --- | --- |
| `disk_test` | `a workspace file is a hard link` |
| `eintr_test` | `under injected EINTR: initialised .mochi` (message varies) |
| `lockfree_test` | `rd.1 is not a prefix of the final log` |
| `auto_land_notice_test` | fails with **no FAIL line at all** |

**Not caused by the conversion** — established before reporting it: I fetched main's own
unconverted copies with `mochi show`, ran those from their real locations, and all four
fail identically. **Not a TMPDIR filesystem issue** either: `/tmp` and the repository are
both btrfs here, and all four still fail with `TMPDIR` on the repository's filesystem.

So they are broken for everyone on head, or broken on this machine's configuration, and
with one machine I cannot tell which. Filed as **C27-R-four-suites-red-on-head** for
whoever owns each. It matters for the same reason the flake did: an agent who runs the
gate today sees four red lines and has to decide they are "known red", and a red line
that is routinely ignored stops being evidence.

## 20. `lockfree_test`'s "not a prefix" is a stale check, not a consistency bug

The lead was right to ask for this one directly: a concurrent reader seeing a log that
is not a prefix of the final one would be a real consistency bug. It is not one.

Reproduced with the temp dir kept, then read the artefacts rather than inferred:

```
rd.1 (1 line):        1 setup
final.log (13 lines): 13 w  edit 12          <- newest first
                      …
                       1 setup
```

`rd.1` is a **genuine state of the store** — one change, `setup`. The final listing is
**newest first**, so an early read is a *suffix* of it, and the suite's
`head -n $n final.log | cmp - rd.$i` was comparing `13 w edit 12` against `1 setup`.

The lock-free read property holds. The *check* was written when the local `mochi log`
printed oldest-first and unbounded; **C27-R-log-parity** made the local log the remote
one — newest first, and only the 20 most recent unless asked. At 40 edits the suite's own
final-count assertion (`N + 1` lines) was unsatisfiable for the same reason, which is the
tell that the suite, not the store, had gone stale.

Fixed: readers and `final.log` pass `-n 1000000`; a read of n changes must equal the
**last** n lines of the final listing — with newest-first, exactly "the oldest n changes",
the state the store really was in; and the wording says *a state the store was in*,
because "prefix" is now the wrong word. Three consecutive runs at 40 edits, 23–24
lock-free reads each: all pass.

This is the third thing the log-parity change quietly broke for me — after my P5 check
and the mogi harness's change count. Each time the symptom pointed at the store and the
cause was a reader that assumed the old format.

## 21. The derived ports my first conversion missed, found by the loop

The 12-round loop caught `remote_test` failing **once in nine runs**, and it was the same
bug I had just fixed, in the sites my converter did not reach:

```
OSError: [Errno 98] Address already in use
  socketserver.TCPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
```

My regex rewrote every assignment *ending* in `PORT=` — which by luck caught
`TCPORT=`/`BPORT=` — but not `NP=$((PORT + 3))` or `VP=$((PORT + 1))`, the ports of
remote_test's own stand-in HTTP servers. **A derived port is not free because `PORT`
was.** Converted in five more files (`remote_test`, `refresh_refusal_test`,
`cove_link_mochi_test`, `cove_link_forward_test`, `foot_reuse_test`); there are now no
`$((PORT ± N))` ports anywhere in `tools/`.

Verified on protocol 4: `remote_test` PASS, `refresh_refusal_test` ok,
`foot_reuse_test` mismatches 0.

That the loop found this is the argument for the loop. One pass of each suite would have
shown green, and the residual 1-in-9 would have gone on looking like the flake I had just
claimed to fix.

## 22. Protocol 4, and `mochi upgrade` now works on NixOS

The bump refused my protocol-3 client on `refresh` (reads kept working, which is how I
could still fetch at head). `mochi upgrade --remote … --output <scratch>` then did
something this fleet's notes say is impossible here: it fetched the published
linux-x86_64 client, found it cannot execute on NixOS — the `nix.dev` stub-ld message
that is `C27-R-client-upgrade-nixos`'s original diagnosis — and then **built the
hash-checked published source with lake**, finishing `upgraded mochi to protocol 4, build
1676`. That client refreshed my workspace against production.

So the note that item produced, "a NixOS host must build from its workspace instead of
upgrading", is now stricter than necessary. Recorded as an amendment on the item rather
than reopening it; the line to soften lives in `tools/skills/mochi-fleet/SKILL.md`.

**And both modes fixtures now pass** on 1680 — itemsc's client half landed, so a chmod
and a symlink survive a landing, *and* a rename keeps them. `C27-R-land-drops-modes` is
done, both halves, with the gate at **13 passed, 1 still failing as expected, 0 failed**.

## 23. The mode strip has already hit main, twice (read-only audit, 2026-12-15)

Asked whether a refresh-then-land had already stripped exe bits since 1676. It had.
Read-only: the forge exposes no modes (`/api/forge/files`, `/tree`, `/change/N` have no
mode field; `/api/forge/modes` is 404), so modes were read from checkouts'
`ws/NAME/.mochi/modes` at `--base N` of landed changes, which lands nothing and appends
only a `workspace_new` event.

| change | modes on main |
| ---: | --- |
| 1675 | **0** — modes begin at 1676, so nothing existed to lose before it |
| 1684 | 0 |
| **1685** (itemsc) | **5**: `tools/refresh_sides_test.sh`, `tools/modes_land_test.sh`, `tools/modes_mirror_test.sh`, `tools/fuzz/regress/walk_dangling_symlink_aborts.sh`, `tools/fuzz/regress/walk_symlink_dir_lands_twice.sh` |
| 1686 | 5 |
| **1687** (tests) | **1** — only `refresh_drops_modes.sh`; **all five were stripped** |
| 1688 | 5 — restored |
| **1689** (itemsc, head) | **5**, and `refresh_drops_modes.sh` has **lost** its bit |

Two strips, each by the next agent's landing: 1687 reverted the five itemsc set at 1685;
1689 restored them but reverted the one tests set at 1687. At head exactly one file is
wrong — `tools/fuzz/regress/refresh_drops_modes.sh`, tests's own fixture for this bug.

**Cove:** no modes at all, at 123 and 124 — zero executables, zero symlinks, an empty
modes file. Nothing was stripped because the store never had modes; they live only on
GitHub, where `keepmodes` protects them by path. Filed as
**C27-R-cove-modes-reimport**, waiting on Kiran's yes *and* on the strip being fixed
first, or a re-import's 69 modes would be reverted by the next landing.

# ======== Handoff ========

The board carries the rest: **C27-R-fuzz-handoff** (the box sweeps, their logs, how to
stop them, and the slice rules), **C27-R-cove-modes-reimport** (waiting on Kiran), and
**C27-R-daemon-crash-flake** (the port conversion's final state: 1669 and 1682, no
`$$ % 20000` and no `$((PORT + N))` left in `tools/`).

Open findings of mine, for whoever picks them up: **C27-R-cove-concurrent-oom** (crit,
pre-1531 configuration only), **C27-R-cross-project-land** (crit, routed to tests),
**C27-R-textgate-scope**, **C27-R-four-suites-red-on-head** (three left after lockfree),
and **C27-R-project-identity-inert** which 1630 closed.

If one thing survives from today, let it be the habit the counters encode: **a green run
is a claim about what ran, not about what works.** Three sweeps today were green because
nothing landed, a fixture passed because its baseline was absent, a monitor said "no
impact" while production was degraded, and a suite went red for a check that had gone
stale rather than a store that had gone wrong. Every one was found by asking what the run
actually did, not by trusting its exit code.
