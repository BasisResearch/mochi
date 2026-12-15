# Why a verified VCS keeps hitting bugs: today's four, by layer

tests, 2026-12-14, at the lead's request for Kiran. Audit of four correctness bugs
found today. For each: the layer, the file and function, and the theorem that would
have caught it, stated against the existing spec.

**The short answer.** Three of the four were not failures of a proof. They were
places where **no statement existed to prove**. The one that touches a proof touches
a *premise* the proofs name and the shell is trusted to maintain. Mochi's proofs are
overwhelmingly of the form "this fast function equals that reference function"; the
reference function is then the specification, and where the reference is wrong, every
equality above it is still true. 1176's own report says it plainly: *"Both failures
are present in the unchanged reference planner. No divergence between a proved
optimization and its reference was established."*

## The table

| # | Bug | Layer | File and function | The theorem that would have caught it |
|---|---|---|---|---|
| 1 | `pull` after a `clone` leaves a store that no longer loads: "duplicate change 1175" | **Trusted shell** -- an assumption that was *already written down* and had no detector | `docs/TCB.md`'s `lockStore` row (the assumption), and the shell's `flock` on `.mochi/lock`; the model side is `spec/Mochi/Remote/Server.lean:137` `pullMake`, whose comment names the premise | None in the model, and that is the finding -- see below |
| 2 | `resolve` with an emptied file returns exit 0, then the next refresh restores the other side: the resolver's decision is lost | **Silent spec, proved core** | `spec/Mochi/Impl/Agent/Cli.lean:2659` `runAOn`'s `.resolve` branch: the only admission gate is `undecided st (baseOn st b).1 ids` | `resolve_keeps_decided` |
| 3 | A failed `resolve` (exit 5) still commits a change and adds a second flag | **Silent spec, proved core** | `spec/Mochi/Impl/Agent/Cli.lean:2659` calls `landChecked` and passes `resolveExtra` (`Cli.lean:2067`), whose last line `if still.isEmpty then exitOk else exitUnresolved` (`:2077`) decides the exit **after** the batch is already fixed -- and which also emits the `resolve` event | `resolve_failed_no_batch` |
| 4 | The conflict sides a flagged land tells you to read do not exist locally until a refresh | **Silent spec, at the core/shell boundary** | `spec/Mochi/Impl/Agent/RetryR.lean:175` `refreshSides`, which matches `| .refresh ws _ =>` and returns `acts` unchanged for every other command, so a flagged `land` writes no sides | `flagged_reply_writes_sides` |

## 1, and why it has no theorem rather than a broken one

**Reproduced and fixed by claude-s4p8 (C27-R-pull-race), after this audit was first
posted. Their finding is sharper than my original row and corrects part of it.**

`pullApply` (`Server.lean:123`) already does the right dynamic check: it loads
`(lo ++ so, ll ++ sl)` and refuses the remote's store on `.error`. A duplicate change
makes `FState.load` fail, so the *model* refuses it. `pullMake` then guards the append
on `co' = co ∧ cl' = cl`, the store being unchanged between request and append.

**The mechanism, which I had wrong.** I implied that removing a stale `.mochi/lock`
was itself the hazard. It is not: a *leftover* lock file blocks nobody and is harmless,
because `flock` is held on the **open file, not on the name**. The hazard is removing
the lock while a live process holds it -- then the next `mochi` creates a new file at
the same name, locks *that*, and both processes believe they hold the store. Two
`mochi pull`s both validate against the same base and both append. s4p8's artifact
decodes exactly so: the log holds changes 1175-1186 twice, the first 65,106 bytes
matching production exactly, and `Foot.sstep` refusing the repeated `submit` is the
"duplicate change 1175" every later load reports. `tools/remote/pull_race_test.sh`
reproduces it deliberately, and the arm that only leaves and removes a lock file with
no live holder is clean.

**And the assumption was already written down.** `docs/TCB.md`'s `lockStore` row says:
*"Unproved decision: `mochi` processes run one at a time, which is the store protocol's
model (one process); parallel agents would otherwise load the same state and both write
change `n + 1`."* So nothing in the proved core was wrong, and the premise was not even
hidden -- **what was missing was any detection when that assumption fails.** That is a
sharper statement of this audit's conclusion than my own: the gap was not an unstated
assumption but an unmonitored one.

**Fixed in 1302** by a lock-mark check immediately before the append: the process that
takes the lock writes a mark into the file it locked and re-checks it before appending,
refusing with a message naming the cause (`docs/TCB.md`'s new `lockMark` row, which is
explicit that it is *a detector rather than a lock*). `PullClientB.accepted_loads`
landed with it, and is the ByteArray client's version of C5's first conjunct.

**Still open, and s4p8's**: the shell half -- that the appended bytes are exactly the
batch `pullApply`/`landChecked` validated, appended under the lock -- which no theorem
can carry today because the shell chooses the offsets. It goes in `docs/TCB.md` as an
obligation with the Lean statement of the model side beside it, cross-referenced with
C27-R-spec-C5 so neither half is mistaken for the whole.

## The theorems, in Lean, against the existing spec

```lean
/-- 3. A resolve that does not succeed commits nothing. The exit code is the last
    `.exit` of the reply; `Crash.batchOf` is the store effect. -/
theorem resolve_failed_no_batch (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (o l : Bytes) (st : FState) :
    (Crash.batchOf (runAOn (.resolve ids ws it rd j) inp o l st)).1 ≠ none →
      exitCode (runAOn (.resolve ids ws it rd j) inp o l st) = some exitOk

/-- 2. A resolve that succeeds leaves main holding exactly the bytes the resolver
    submitted at each path it decided. `f` is a named `F` id and `p` its path. -/
theorem resolve_keeps_decided (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (o l : Bytes)
    (st st' : FState) (f : Nat) (p : List String)
    (hok : exitCode (runAOn (.resolve ids ws it rd j) inp o l st) = some exitOk)
    (hafter : afterOn st (runAOn (.resolve ids ws it rd j) inp o l st) = some (.ok st'))
    (hid : s!"F{f}" ∈ ids)
    (hp : keyPathV (LogF.srcH st) (Repo.files (LogF.srcH st)) ["f", toString f] = some p) :
    fileAt st'.headView p = (mkWorkspace inp.files).lookup p

/-- 4. A reply that exits flagged with an open conflict also writes that conflict's
    side into the workspace, so the file it tells the agent to read exists. -/
theorem flagged_reply_writes_sides (cmd : ACmd) (ws : String) (inp : Input)
    (o l : Bytes) (st : FState) (b : Base) (f : Nat) (p : List String)
    (hws : cmd.workspace = some ws)
    (hx : exitCode (runAOn cmd inp o l st) = some exitFlagged)
    (hbase : Base.parse inp.base = some b)
    (hopen : (f, p) ∈ undecided st (baseOn st b).1 []) :
    ∃ bytes, safeWrite (underDir (wsDir ws) (sidePath f p)) bytes
               ∈ runAOn cmd inp o l st
```

`exitCode` is `ResolveAtomic.exitCode` (1176); before 1176 it is the last `.exit` of
the action list. `sidePath` is the numbered-side path `sideWrites` already builds
(`RetryR.lean:150`). Everything else -- `runAOn`, `Crash.batchOf`, `afterOn`,
`fileAt`, `headView`, `undecided`, `keyPathV`, `mkWorkspace` -- is existing spec.

## What the pattern says, for Kiran

Every one of 2, 3 and 4 is a property **of a command's reply and its effect together**.
Mochi has a great deal proved about each half separately: that the planner is
deterministic, that the fast planner equals the reference, that a batch is appended
atomically, that `load` rejects a malformed store. What it has almost nothing of is
the join: *what the reply promises and what the store does must agree*. Bug 3 is
"the reply says it failed, the store says it landed". Bug 4 is "the reply names a
file, the workspace does not have it". Bug 2 is "the reply says resolved, main says
otherwise". Those are one missing family, not three accidents.

# The three specs worth adding

Not built. Each is an exact statement against the existing spec, with what proving it
would cost. Ordered by value, which here means "how large a class of today's bugs it
closes", not by how easy it is.

## S1. A refusal has no effect, for every command

```lean
/-- If a command's reply refuses -- any exit that is neither `exitOk` nor
    `exitFlagged` -- then it changes no store, no workspace and no event log. -/
theorem refusal_has_no_effect (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    (∀ n, exitCode (runAOn cmd inp o l st) = some n → n ≠ exitOk ∧ n ≠ exitFlagged) →
      (Crash.batchOf (runAOn cmd inp o l st)).1 = none ∧
      (runAOn cmd inp o l st).all (fun a => !writesWorkspace a) = true ∧
      (runAOn cmd inp o l st).all (fun a => !isEvent a) = true
```

**Catches:** bug 3 directly, and the whole class behind it. `exitFlagged` has to be
carved out because a flagged land legitimately commits.

**Cost.** Moderate, and front-loaded on definitions rather than proof. `writesWorkspace`
and `isEvent` do not exist as predicates -- `sideWrites_notAppend` (`RetryR.lean:189`)
shows the shape with `WsNewB.notAppend`, so there is precedent to copy. The proof is a
case split over `ACmd`'s eleven constructors; each branch is a `simp` on the planner's
own `if`s. Mostly mechanical, but it must be proved once per command and the resolve
and land branches are the long ones. **Estimate: the definitions plus eight or nine
easy branches and two hard ones.** 1176's `ResolveAtomic.failed_no_effects` is this
theorem for one command, so its proof is a template and a sanity check on the shape.

## S2. A successful resolve's decision is what main ends up holding

```lean
theorem resolve_keeps_decided (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (o l : Bytes)
    (st st' : FState) (f : Nat) (p : List String)
    (hok : exitCode (runAOn (.resolve ids ws it rd j) inp o l st) = some exitOk)
    (hafter : afterOn st (runAOn (.resolve ids ws it rd j) inp o l st) = some (.ok st'))
    (hid : s!"F{f}" ∈ ids)
    (hp : keyPathV (LogF.srcH st) (Repo.files (LogF.srcH st)) ["f", toString f] = some p) :
    fileAt st'.headView p = (mkWorkspace inp.files).lookup p
```

**Catches:** bug 2, and it is the only one of the three that states what `resolve`
is *for*. Today `resolve`'s meaning is "a landing with a callback that counts open
items"; nothing says the resolver's decision is honoured.

**Cost.** The highest of the three, and the one worth asking Kiran about rather than
just doing. It needs a lemma that a landing's snapshot writes the workspace's bytes at
a key the landing decides -- close to `snapshot_correct` (`Impl/Workspace.lean`) but at
one key rather than the whole view, and `snapshotU_untouched`
(`Impl/Proof/SnapshotUntouched.lean`) is the nearest existing shape. **The risk is that
it is false as stated** for a resolve whose base has not seen every writer, which is
exactly what 1176's `ResolveSeen.covered` now forbids -- so the honest version may need
`ResolveSeen.covered` as a hypothesis, which makes it a theorem about the *post*-1176
planner and not a gap-finder for the original. Worth stating precisely for that reason:
it would have forced the `covered` precondition out into the open before the bug did.

## S3. A reply that names a local file guarantees the file

```lean
/-- Every workspace path a reply's text mentions is a path that same reply writes,
    or one the workspace already holds. -/
theorem reply_names_only_present_files (cmd : ACmd) (ws : String) (inp : Input)
    (o l : Bytes) (st : FState) (p : List String)
    (hws : cmd.workspace = some ws)
    (hp : p ∈ pathsMentioned (runAOn cmd inp o l st)) :
    (∃ bytes, safeWrite (underDir (wsDir ws) p) bytes ∈ runAOn cmd inp o l st)
      ∨ (mkWorkspace inp.files).lookup p ≠ none
```

**Catches:** bug 4, and every future instance of a reply instructing an agent to read
something that is not there -- which for a fleet of agents is a correctness bug, not a
UX one, since the agent's next action is predicated on it.

**Cost.** Cheap to prove, awkward to state. `pathsMentioned` does not exist and has to
parse paths out of reply text, which is the wrong shape -- text is not a good subject
for a theorem. **The better version restricts to the structured replies**: have the
flagged reply carry the side paths as JSON fields (it already carries `open` and
`open_by`), and state S3 over those fields instead of over prose. That turns it into a
small, honest theorem and makes the reply machine-readable for agents at the same time.
I would propose that reshaping to Kiran rather than the text version.

# The fourth gap, which is not a spec

Bug 1 cannot be closed by a theorem inside the model, because the model already checks
it (`pullApply` loads before appending) and the hole is between the model and the disk.
The two options are a proof obligation on the shell's append -- that the bytes written
are the batch validated -- which means growing the TCB's *obligations* rather than its
size, or a cheap dynamic belt: load the store once after appending a pull and refuse to
leave a store that does not load. The second is not a proof and would not satisfy
`docs/TCB.md`'s standard, but it would have turned a corrupted store into a refused
pull. Worth Kiran's call on which, since it is the only one of the four that is about
the trusted boundary rather than about a missing statement.
