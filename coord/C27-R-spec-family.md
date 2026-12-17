# The reply/effect spec family: exact statements for review

tests, 2026-12-14. Kiran approved generalising C27-R-bug-audit's finding from four
bugs to the class. **Nothing here is built.** The lead asked for the statements,
their costs and their hypotheses first, because hypotheses are where specs go wrong.
Three of these I believe are false or conditional as first stated, and they are
marked **RISK** with what I think the honest version is.

The family has three layers: a shared schema (S0), one theorem per layer over every
command (A and B), and one intent per command (C).

---

## S0. The schema

Everything below is stated over the existing reference planner `runAOn` and the
existing `Action` type (`Impl/Cli.lean:142`), whose nine constructors are the whole
effect surface: `append` (store), `write` (workspace), `appendAfter` (event log),
`rmtree` (workspace removal), `mkdir`, and `out`/`err`/`exit` (reply only).

**`exitOf` already exists** (`Impl/Cli.lean:155`, the last `.exit`). No new helper.

```lean
/-- What a command did, as opposed to what it said. -/
structure Effect where
  batch  : Option Crash.Batch          -- the store append, via Crash.batchOf
  writes : List (String × Bytes)       -- workspace writes
  rmdirs : List String                 -- workspace removals
  events : List (String × Bytes)       -- appendAfter, the event log

def effectOf (acts : List Action) : Effect :=
  ⟨(Crash.batchOf acts).1,
   acts.filterMap (fun a => match a with | .write f b => some (f, b) | _ => none),
   acts.filterMap (fun a => match a with | .rmtree d => some d | _ => none),
   acts.filterMap (fun a => match a with | .appendAfter f b => some (f, b) | _ => none)⟩

/-- The exits that mean the command refused. Named positively on purpose: see RISK A. -/
def refusalCode (n : Nat) : Bool := n == exitFailed || n == exitUsage || n == exitUnresolved
```

**Cost of S0: small.** Four projections and a predicate, no proof. It is the only
part I would land without review, and everything else depends on it.

---

## S0a. Every statement's subject is the whole command

**Added after fuzz finding 1, which is the exact failure this rule prevents.**
`spec/Mochi/Impl/Agent/CliProof.lean:561` `refresh_open` is a TRUE theorem saying a
refresh onto a conflicted main, of a workspace with edits, refuses and writes nothing.
The command still appends: `refreshActs` (`Impl/Agent/Cli.lean:2544`) prepends
`Fast.run (.mergeHeads ..)` in the multi-head branch, and that append is in the batch
before `refreshOn` is reached and stays there whatever `refreshOn` answers. The
theorem's subject is `refreshOn`; the command is `refreshActs`. A true theorem about an
inner function therefore reads as if this family's A already held for that command,
while the binary refuses with "your workspace is unchanged" after moving main's
frontier.

**The rule: every A and C statement's subject is `runAOn cmd inp o l st`, the whole
command, never an inner function.** Checked against each statement below: A, C1, C2,
C3, C4 and C6 are all stated at `runAOn`. **C5 is the deliberate exception** -- its
subject is `pullApply`, because `mochi pull` is a client-side shell flow with no
`runAOn` branch at all, and that is exactly why it is posted as the model half of a
joint obligation with the shell half rather than as a spec in its own right.

**A consequence for A's build: A's `.refresh` case is FALSE TODAY**, by finding 1. That
is the spec doing its job -- it refuses to be proved until the bug is fixed. itemsc is
fixing `refreshActs`; A can be proved for the other nine constructors meanwhile and its
refresh case lands when theirs does. **A must not be weakened to accommodate it.**

## A. A refusal has no effect

```lean
theorem refusal_has_no_effect (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (n : Nat) (hx : exitOf (runAOn cmd inp o l st) = some n) (hr : refusalCode n = true) :
    effectOf (runAOn cmd inp o l st) = ⟨none, [], [], []⟩
```

**Catches:** bug 3 and its class.

**RISK A, and why `refusalCode` is a positive list.** The lead's formulation was "any
exit other than `exitOk` or `exitFlagged`". **That is false as stated.** `exitOpen`
(4) is returned by `obligations` on a *successful* read -- `Foot/Reads.lean:535`
`queueActs`, `let code := if q.isEmpty then exitOk else exitOpen`, in a reply whose
own field is `("ok", .bool true)` -- and by `conflicts` the same way
(`Hot/Flags.lean:373`, `Foot/ConflictsRead.lean:124`). Those commands happen to have
no effect, so the exclusion form would come out true, but for the wrong reason, and
the first command that reports open items *and* writes would break it silently. The
four refusal codes are `exitFailed`, `exitUsage` and `exitUnresolved`; `exitOpen` and
`exitFlagged` are successes that carry news.

**Hypotheses it needs:** none beyond the two above. Note it is stated on `runAOn`,
the reference planner, which is the point -- the optimised planners inherit it
through the existing `runAOn*_eq` chain rather than needing their own.

**Cost: moderate, front-loaded on cases, not on difficulty.** Ten `ACmd`
constructors. Seven (`wsRm`, `conflicts`, `obligations`, `claim`, `release`,
`status`, `wsNew`) are a `simp` on the planner's own `if`s. `refresh` is one step
harder because of `refreshSides`. `land` and `resolve` are the real work: both go
through `landChecked`, so the proof needs a lemma that `landChecked`'s action list
has no `append` when its callback returns a refusal code -- which post-1176 is
`ResolveAtomic.failed_no_effects` for resolve, so **that proof is the template and
the land case is its twin.** Estimate: S0 plus seven easy branches, one medium, two
that each want a `landChecked` lemma.

---

## B. The reply agrees with the effect

This needs the JSON reshape, which subsumes old S3. Today the flagged reply says in
prose which side files to read; nothing ties that to the writes. `ResolveSeen`
already emits `("committed", .bool false)` (`ResolveSeen.lean:99`), so the precedent
for a machine-readable claim exists.

```lean
/-- What a reply claims, parsed from its own JSON object. -/
structure Claim where
  committed : Bool
  change    : Option ChangeId
  wrote     : List (List String)          -- workspace paths the reply says it wrote
  sides     : List (Nat × List String)    -- (inode, path) of each side written
  flags     : List (ChangeId × List Flag)

def claimOf (acts : List Action) : Option Claim  -- from the single outJ object

theorem reply_agrees_with_effect (cmd : ACmd) (inp : Input) (o l : Bytes)
    (st st' : FState) (c : Claim)
    (hj : (cmd.json = true))
    (hc : claimOf (runAOn cmd inp o l st) = some c)
    (hafter : afterOn st (runAOn cmd inp o l st) = some (.ok st')) :
    (c.committed = ((effectOf (runAOn cmd inp o l st)).batch ≠ none))
  ∧ (c.change = (if c.committed then some st.nextChange else none))
  ∧ (∀ p ∈ c.wrote, ∃ b, (underDir (wsDir ws) p, b) ∈ (effectOf (runAOn cmd inp o l st)).writes)
  ∧ (∀ fp ∈ c.sides, ∃ b, (underDir (wsDir ws) (sidePath fp.1 fp.2), b)
        ∈ (effectOf (runAOn cmd inp o l st)).writes)
  ∧ (c.flags = rowsOf st' )
```

**Catches:** the whole "the reply says X, the store did Y" family, which is where bugs
2, 3 and 4 all live.

**BUG 4'S CLAUSE IS RESTATED, because the bug does not reproduce at 1292.** Fuzz went
looking for it with a check of exactly this shape and found the opposite. A flagged land
says *"next: mochi refresh WS before resolving. Conflicting sides will be in ...;
refresh also saves your current file as *.workspace-N"* -- future tense, and conditional
on the refresh it tells you to run. So the land is not naming a file that is not there;
it is telling the agent to refresh. The one command that says sides *are* saved is
`refresh`, and it had written them every time. Their harness rule is now "only a
past-tense claim is a claim", and under it there were no violations in any run. So
`flagged_reply_writes_sides` as posted in the audit would be **false of the current
client**, and B's sides clause must be stated **over `refresh`** -- or over the reply's
structured fields, which is the reshape B3 already requires. What remains true of bug 4
is only its structural half: a flagged land writes no side *files* and carries the sides
as diffs in its `--json` reply, so an agent that wants files must refresh. That is a
design, not a mismatch.

**RISK B1.** The last clause (`c.flags = rowsOf st'`) is the one I would cut first.
A reply reports the flags of the change it just landed, not the store's whole flag
table, and I do not yet know a function in the spec that names exactly "the flags
this reply should carry". Stating it wrongly would be worse than omitting it, so I
propose landing B without the flags clause and adding it only once there is a
function to point at.

**RISK B2.** `ws` appears free in the statement above; it has to come from `cmd`,
and only six of the ten constructors carry a workspace. The real statement needs
`cmd.workspace = some ws` as a hypothesis, which makes the `wrote` and `sides`
clauses vacuous for `conflicts` and `obligations` -- correct, but worth saying out
loud so nobody reads B as covering them.

**RISK B3, the one that needs your call.** B is only as good as `claimOf`, and
`claimOf` parses the reply's own JSON. If `claimOf` is written to match what the
planner happens to emit, B proves nothing -- it becomes another "this function
equals that function", which is precisely the disease the audit named. **B is only
worth proving if `Claim`'s fields are defined from the store side and the planner is
then obliged to fill them.** I think that is achievable and it is the single most
valuable item in this document, but it means the reshape is not cosmetic: the JSON
builder becomes a function *of* the effect, not a parallel description of it.

**Cost: the largest, and the most valuable.** The reshape touches every `outJ` site
for the six workspace commands. The proof then follows the planner's structure. I
would not estimate this honestly without doing the reshape first; the reshape alone
is a day's work and is a prerequisite for the proof rather than part of it.

---

## C. Per-command intent

One statement per constructor. The read-only six collapse into a single theorem.

### C1. `resolve` keeps the decided bytes (old S2)

```lean
theorem resolve_keeps_decided (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (o l : Bytes)
    (st st' : FState) (f : Nat) (p : List String)
    (hok : exitOf (runAOn (.resolve ids ws it rd j) inp o l st) = some exitOk)
    (hafter : afterOn st (runAOn (.resolve ids ws it rd j) inp o l st) = some (.ok st'))
    (hid : s!"F{f}" ∈ ids)
    (hp : keyPathV (LogF.srcH st) (Repo.files (LogF.srcH st)) ["f", toString f] = some p) :
    fileAt st'.headView p = (mkWorkspace inp.files).lookup p
```

**RISK C1, unchanged from the audit and now confirmed as the shape.** This is false
for a resolver whose base has not seen every landed writer -- which is exactly bug 2,
and exactly what 1176's `ResolveSeen.covered` now forbids. So the provable statement
needs `ResolveSeen.covered R b ids = true` as a hypothesis. **That makes C1 a
theorem about the post-1176 planner, not a gap-finder for the original** -- which is
fine and is the honest framing: the spec records why the precondition exists.

### C2. `land` puts the workspace's edits on main

```lean
theorem land_lands_edits (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (o l : Bytes)
    (st st' : FState) (b : Base) (p : List String)
    (hok : exitOf (runAOn (.land ws ag it rd j) inp o l st) = some exitOk)
    (hafter : afterOn st (runAOn (.land ws ag it rd j) inp o l st) = some (.ok st'))
    (hbase : Base.parse inp.base = some b)
    (hclean : undecided st (baseOn st b).1 [] = []) :
    fileAt st'.headView p = (mkWorkspace inp.files).lookup p
```

**RISK C2.** As written this says a clean landing makes main's content equal the
workspace's at *every* path, which is false when main moved under the workspace: a
landing from a stale base keeps main's newer content at paths the workspace did not
touch. The honest version restricts `p` to the landing's own writes, i.e.
`p ∈ changedPaths (st.changeView (baseOn st b).1) (mkWorkspace inp.files)`-ish --
and I do not have a function for "the paths this landing wrote" that is not itself
the snapshot. **This one I would state only after C1 is proved**, because C1's proof
will produce the per-key lemma C2 needs.

### C3. `refresh` never loses a byte the user wrote

```lean
theorem refresh_keeps_edits (ws : String) (j : Bool) (inp : Input) (o l : Bytes)
    (st : FState) (p : List String) (bytes : Bytes)
    (hok : exitOf (runAOn (.refresh ws j) inp o l st) = some exitOk)
    (hp : (mkWorkspace inp.files).lookup p = some bytes) :
    ∃ q b, (underDir (wsDir ws) q, b) ∈ (effectOf (runAOn (.refresh ws j) inp o l st)).writes
         ∧ (q = p ∨ isSidePath q) ∧ b = bytes
```

"every file the workspace held is still on disk afterwards, at its own path or at a
side path." **This is the one I most want**, because it is the invariant bug 4 was a
corner of, and because 1176's `.mochi/conflicts/PATH.workspace-N` recovery writes
exist precisely to make it true. **RISK C3:** "never loses a byte" at *line*
granularity, as the lead phrased it, is stronger than this file-granularity version
and I do not think it is true -- a refresh legitimately rewrites a conflicted file to
one side, and the user's version survives only as the recovery copy, not line by
line. I propose the file-granularity statement and flag that the line-granularity
reading is not what the code does.

**C3 IS FALSE TODAY, and is owned elsewhere.** Fuzz finding 0 is exactly C3's
counterexample: where another landing removed or renamed a path the workspace had
edited, `mochi refresh` deletes the edit and still reports "keeping its edits" -- three
independent instances in the sweep. itemsc is fixing it. Per the lead, **itemsc writes
C3**, not me: the statement has to match what their fix does at a removed or renamed
path (keep it? relocate it? recovery copy?), and a statement written against behaviour
someone else is actively changing is a statement written twice. I hold the schema, will
adapt S0 to whatever C3 needs, and review C3 against the family rather than authoring
it. Proposed on the board for itemsc to agree.

### C4. `workspace new` matches its base

```lean
theorem wsNew_is_checkout (name : String) (base : Option ChangeId) (j : Bool)
    (inp : Input) (o l : Bytes) (st : FState) (i : ChangeId) (W : Workspace)
    (hbase : base = some i)
    (hok : exitOf (runAOn (.wsNew name base j) inp o l st) = some exitOk)
    (hco : (st.changeView i).checkout = some W) :
    ∀ p b, W.lookup p = some b →
      (underDir (wsDir name) p, b) ∈ (effectOf (runAOn (.wsNew name base j) inp o l st)).writes
```

**Cost: the cheapest of C**, because `FView.checkout` (`Impl/Fast/Snapshot.lean:27`)
is already the definition of what a checkout is, so this is close to unfolding. Good
first C to prove, and a good one to hand to someone else.

**RISK C4, found by codex-loaded-reads after this was posted, and my statement was
wrong.** `checkoutActs` filters paths containing `.mochi`; `FView.checkout` does not.
So the forward direction above is **false** for a checkout holding such a path -- it
claims every `(p, b)` of the checkout is written, and those are not. The statement
needs that filter as a hypothesis or in its conclusion. This is the fourth statement
in this family to need a hypothesis it did not have, after A's `exitOpen`, C1's
`covered` and C3's granularity. C4's owner is investigating a checked counterexample
and owns the corrected wording.

### C5. `pull` and `clone` leave a prefix with no duplicate changes

```lean
theorem pull_keeps_prefix (lo ll so sl : Bytes) (b : Crash.Batch) (acts : List Action)
    (hp : pullApply lo ll (.store so sl) = (some b, acts)) :
    (FState.load (lo ++ so) (ll ++ sl)).isOk = true
  ∧ lo.isPrefixOf (lo ++ so) ∧ ll.isPrefixOf (ll ++ sl)
```

**RISK C5, and this is a boundary not a spec.** The first conjunct is what
`pullApply` (`Remote/Server.lean:123`) *already checks dynamically*, so proving it is
near-trivial and catches nothing. Bug 1 is not inside this statement: it is that
nothing ties the bytes the shell appends to `b`, and nothing proves the lock
discipline `pullMake`'s own comment names. **So C5 as a Lean theorem is cheap and
nearly worthless, and the real work is P6's.** Per the lead, P6 owns pull's shell
side; I propose C5 is written as the *model half* of a joint obligation, and the
shell half is P6's to state, with the two named in each other's board items so
neither is mistaken for the whole.

### C6. The read-only commands have no effect at all

```lean
theorem reads_have_no_effect (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hr : cmd.isRead = true) :
    effectOf (runAOn cmd inp o l st) = ⟨none, [], [], []⟩
```

for `conflicts`, `obligations`, `status` (and `wsNew`/`wsRm` are *not* reads).
**Cost: small**, and it subsumes six of A's ten branches, so **it should be proved
before A** and used by it.

---

## Build order, and what to split

The lead's order was A, then B, then C1, then the rest. I propose one change: **C6
before A**, since it discharges six of A's ten cases and is nearly free.

So: **S0 -> C6 -> A -> C4 -> B(reshape) -> B(proof) -> C1 -> C3 -> C2 -> C5(model half)**.

**Independent, and worth handing out through the board:**
- **C4** (`wsNew_is_checkout`) -- self-contained, cheapest, touches nothing else.
- **C5 model half** -- to pair with P6's shell half; P6 owns pull.
- **The B reshape** is NOT independent and should not be split: if two people shape
  the JSON and the `Claim` structure separately, B becomes a function-equals-function
  theorem again (RISK B3).

**What I would ask Kiran directly:** B3 is the real question in this document. A
reply-agrees-with-effect theorem is only worth its cost if `Claim` is defined from
the store side and the planner is obliged to fill it, rather than `claimOf` being
written to match whatever the planner emits. That is a design commitment about which
direction the JSON is derived in, and it is the difference between this family
catching the next bug and restating the current behaviour.

---

## C3 as landed (itemsc, 1474): `refresh_keeps_edits`

Stated at `refreshActs`, in `Impl/Agent/CliProof.lean`:

```lean
theorem refresh_keeps_edits (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState)
    (n h : ChangeId) (p : List String) (bytes : Bytes)
    (hb : Base.parse inp.base = some (.change n)) (hone : st.frontier = [h])
    (hp : inp.files.lookup p = some bytes) (hm : p.contains ".mochi" = false)
    (hedit : (fileAt (st.changeView n) p).map joinLines ≠ some bytes)
    (hinj : ∀ q, underDir (wsDir ws) q = underDir (wsDir ws) p → q = p)
    (hbase : underDir (wsDir ws) p ≠ baseFile (wsDir ws))
    (hgone : ∀ st2 : FState, (dropView (viewFilesAny st2 st2.headView) inp.files
        (fun q => (fileAt (st.changeView n) q).map joinLines)
        (recreated ((st.changeView n).get treePath).treeOps.toList
          ((st2.headView).get treePath).treeOps.toList)).lookup p = none) :
    (underDir (wsDir ws) p ∉ rmtreesOf (refreshActs inp j ws o l st) ∧
        ∀ b', Action.write (underDir (wsDir ws) p) b' ∈ refreshActs inp j ws o l st →
          (p, b') ∈ inp.files)
      ∨ mkWorkspace (inp.files.filter fun x => !x.1.contains ".mochi")
          = viewFilesAny st (st.changeView n)
```

**Three deliberate differences from the form posted above, each because the posted one is
false or unprovable as written.**

1. **Not "there exists a write of those bytes".** A refresh emits NO action for a file it
   does not change (`syncActs` skips a path whose bytes the view already holds), so an
   existential over writes fails for every unchanged file -- that is, for most of the
   workspace. What is true, and is what the lost-byte family was about, is that nothing
   REMOVES the file and nothing WRITES OVER it with bytes that are not the workspace's own.
   Same guarantee, stated in the vocabulary the actions actually use (the shape
   `refresh_removes_only_base` and `syncActs_write_source` already use).

2. **The merge route is excepted, not covered.** A workspace that edits line 1 while `main`
   edits line 5 exits 0 and the merge, holding both lines, is written over the file --
   measured, not assumed. So no honest statement at this layer says "the workspace's bytes
   survive at every path": at a path `main` edited under the SAME key, the landing's merge is
   what lands there, which is C2's (`land_lands_edits_core`) subject. The discriminator
   between the two families is the KEY, not the content: all six of `tools/fuzz`'s routes
   change the key at the path, while `main`'s content there may be new, identical, binary or
   absent.

3. **`hinj` and `hbase` are honest side conditions, not hidden assumptions.** The `Action`
   vocabulary names files by STRING (`underDir dir p`), so without injectivity at this path a
   write at a different path with the same rendering could not be told apart, and the
   workspace's own `.mochi/base` marker could not be told from a user file. Both hold of
   every path a directory walk produces. The alternative is to quantify over removals and
   writes and produce a path witness, which is what the earlier theorems do; the explicit
   hypothesis reads better at the command level and there is no `pathStr` injectivity lemma
   in the tree to lean on (worth writing one day -- `splitPath (pathStr p) = p` for paths
   whose components contain no `/`).

**All six routes are covered, not assumed.** `hgone` is discharged, not hypothesised:
`dropView_lookup_none_of_mem` gives it for the five re-keying routes (re-created with new
bytes, with the same bytes, as a binary; renamed away and back; renamed in case only; turned
into a directory and back -- each one `recreated` reports, and `dropView` drops it the moment
the workspace holds bytes of its own there), and `dropView_lookup_none` gives it for the
removal route, where the path is not in the new base at all so the view never had it. The
mechanism half is `syncActs_keeps_edit` and `syncActs_keeps_edit_rest`.

**What is left**, and it is a real gap rather than a wording one: the bridge from "`main`
re-keyed the path" to "the simulated landing's view re-keyed it" -- `refreshActs` builds the
view from a throwaway `landStore`, and `hgone` names that state (`∀ st2`) rather than
deriving it from `st`. Closing it means a `snapshot`-level fact (`kept`/`toMake` carry the
key), which is C2 territory. Flagged rather than assumed away.

Gate on the landing: `statements_changed []`, `spec_defs_changed []`, `ok true`,
`meaning_exact true`.

### C3's other half: the side file (itemsc)

`refresh_keeps_edits` is the planner's half. The guarantee the lead states -- *every edit is
either kept at its path or in a side file* -- needs the client's half too, and it lives in
`Mochi/Remote/ResolveSides.lean`: `add`/`addL` PREPENDS `extras` to a refresh's reply, which
writes the workspace's own bytes to `.mochi/conflicts/<name>.workspace-N` for every conflicted
file, before anything can overwrite the working file. `Mochi/Remote/RefreshKeeps.lean` is the
join:

- `extrasL_keeps_edit` -- a conflicted file the workspace holds bytes at is written to
  `ownPath n p`, the side copy.
- `extrasL_write_mochi`, `extrasL_noRm` -- the recovery copies never stand in for the working
  file: every path they write is under `.mochi/conflicts`, and they remove nothing. With
  `hinj` this is what lets the planner half lift unchanged through the prepended actions.
- `refresh_keeps_edit_or_side` -- the three-way statement at the command: the bytes are in the
  side file, or nothing removes the file and nothing writes over it but bytes the workspace
  itself holds there, or the workspace has no edits at all.
- `addL_refresh_reply` -- the list the theorem is stated on is the reply the client really
  runs (and `addL_eq`/`extrasL_eq` carry it to the byte-array client).

**Measured, because the disjunction is only worth what the binary does** (`tools/refresh_sides_test.sh`):
with `g.txt` conflicted on main, a workspace holding an unlanded edit there is REFUSED (exit
3) and its file is untouched -- no recovery data is written because there is nothing to
recover from; and a workspace whose conflicted file the sync does replace exits 0 with
`g.txt.workspace-3` holding exactly the bytes it had, the reply printing the recovery line
BEFORE the landing line, which is `prependReply` doing what its comment claims.

So the routes are covered as: refused (A, `refresh_refusal_no_effect`) | kept at the path
(the six churn routes, `refresh_keeps_edits`) | in a side file (`extrasL_keeps_edit`) |
merged at the path, which is C2's.

## Coverage table (tests, 2026-12-15, base 1518)

Rows are the `ACmd` constructors -- every command the agent CLI has. Columns are the
family. **proved** names the theorem; **excluded** names why and the item; **n/a** means
the property is not about this command. Nothing here is inferred: every "proved" cell was
checked against the tree at 1518 and every theorem in it is on `[propext, Classical.choice,
Quot.sound]` with no `sorryAx`.

| command | S0 | A (refusal has no effect) | B (reply agrees with effect) | C1 | C2 | C3 | C4 | C5 | C6 | exits_known |
|---|---|---|---|---|---|---|---|---|---|---|
| `wsNew` | ✔ | ✔ `refusal_has_no_effect` (1462) | schema only | n/a | n/a | n/a | ✔ every form, and modes | n/a | n/a | ✔ |
| `wsRm` | ✔ | ✔ `refusal_has_no_effect` | schema only | n/a | n/a | n/a | n/a | n/a | n/a | ✔ |
| `land` | ✔ | **excluded** `refusalUnproved` | ✔ both halves `land_reply_agrees_on_committed` | n/a | ✔ `land_lands_edits_core`, and modes | n/a | n/a | n/a | n/a | ✔ |
| `resolve` | ✔ | ✔ new-batch guard `ResolveRefusal.resolve_refusal_has_no_effect`; unrestricted retry A has executable counterexample | ✔ new-batch refusal half; per-attempt success B has executable retry counterexample | ✔ `resolve_keeps_decided_core` | n/a | n/a | n/a | n/a | n/a | ✔ |
| `conflicts` | ✔ | ✔ via `reads_have_no_effect` | schema only | n/a | n/a | n/a | n/a | n/a | ✔ | ✔ |
| `obligations` | ✔ | ✔ via `reads_have_no_effect` | schema only | n/a | n/a | n/a | n/a | n/a | ✔ | ✔ |
| `status` | ✔ | ✔ via `reads_have_no_effect` | schema only | n/a | n/a | n/a | n/a | n/a | ✔ | ✔ |
| `claim` | ✔ | ✔ `refusal_has_no_effect` (1468) | schema only | n/a | n/a | n/a | n/a | n/a | n/a | ✔ |
| `release` | ✔ | ✔ `refusal_has_no_effect` (1468) | schema only | n/a | n/a | n/a | n/a | n/a | n/a | ✔ |
| `refresh` | ✔ | ✔ `refusal_has_no_effect` (itemsc, 1482) | schema only | n/a | n/a | ✔ `refresh_keeps_edit_or_side` (itemsc) | n/a | n/a | n/a | ✔ |

### What each cell means, exactly

* **S0** is the shared vocabulary (`NoEffect`, `appendsOf`/`writesOf`/`rmtreesOf`/`eventsOf`,
  `refusalCode`, `replyOnly`, `Claim`/`claimOf`). It is definitions, not per-command proofs,
  so it covers every command by construction; a ✔ here claims only that the command's effect
  is expressible in it, which is why it is uniform.
* **A** is `refusal_has_no_effect` over `runAOn`. `resolve`'s cell was the table's one
  exclusion naming an open bug item, and it is now **closed where production runs it**:
  `Remote.ResolveRefusal.resolve_refusal_has_no_effect` proves that a resolve whose exit is
  a `refusalCode` sends no batch, no server event, and a reply with no effect of its own --
  the family's `NoEffect` conclusion over `ResolveAtomic.guard`, the transaction wrapper
  1176 added. The `runAOn` exclusion stays and is now documented rather than bare: the
  REFERENCE planner, the thing every twin is proved equal to, still commits on a refusal,
  and fixing that would have to change every twin in one landing. `land` is excluded under
  `refusalUnproved` (its STORE half is now closed -- `land_main_push`, `land_main_last`,
  `replay_land_main`, `replay_last_land` in `Impl/Fast/LandMainLast.lean` -- so what is left is
  the command-level assembly over `landChecked`/`landWith`/`retryActs`) -- believed
  true, and the fact it was waiting for IS now proved (`landStore_refusal_no_appends`, 1472);
  what is left is the command-level assembly over `landChecked`/`landWith`/`retryActs`.
  **Correction, codex-s4p2, 2026-12-16:** the frames bridge and conditional
  composition now check, but the unrestricted land extension is false when
  `runAOn`'s independently supplied state differs from its store bytes. The
  executable one-file witness returns exitFailed while keeping both appends.
  The exclusion is retained; see [C27-R-land-A](C27-R-land-A.md) for the exact
  input, six proved helpers, and the proposed coherent-entry statement boundary.
* **B**: every land reply now carries `committed`, through ONE shared tail. `land`'s cell is
  both halves -- `land_reply_agrees_on_committed` -- and the field reaches every other
  command's land reply by construction. What follows is how it used to be the thinnest column
  and why the shape changed. The schema (`Claim`, `claimOf` derived from the effect) is
  landed and `land`'s effect half is proved, but **no SUCCESS reply carries a `committed`
  field**, and the field cannot go in through the `xj` hook (53 sites, 20 files, several
  inside existing theorem statements) -- the four reply builders must gain it in one landing.
  The exception is `resolve`'s refusal: those replies have carried `committed: false` since
  1176, so that half needed no new field at all, only the observation that `claimOf` -- which
  reads the action list -- agrees with what the reply says. That is the reply/effect join the
  audit asked for, on one path. Everywhere else "schema only" is the honest cell.
* **C1/C2** are at the shared core over the command's own `doSnapshot`
  (`Impl/Fast/LandResolveKeeps.lean`), one step inside `runAOn`. C1 carries its `covered`
  precondition and pairs with `ResolveNoLoss.resolve_refuses_uncovered` (1377).
* **C3** is at `refreshActs`, the whole command, with the disjunction that makes it true of
  the happy path (written at `p`, at a side path, or the refresh does not write `p`).
* **C4** is `wsNew_actions` + `checkout_writes` for `--base N`, `wsNew_head_actions`/
  `wsNew_head_writes` for `--base head` with one head, and `wsNew_heads_actions`/
  `wsNew_heads_writes` for several heads -- **C4 now covers every form of `workspace new`**.
  The multi-head one is the interesting case: it lands a `mergeHeads` change and checks out the
  RESULT, so its statement is about the merge change's own view, and it carries the batch in
  front of the checkout. That is the path C27-R-refuse-after-append lived on.
* **C5** (pull/clone leave a prefix with no duplicate changes) is **n/a for every row**:
  `pull` and `clone` are not `ACmd` constructors at all, they are separate commands with
  their own entry point. The column is kept so the table matches the agreed family, and the
  work is still open (tests owns the model half, P6 the shell obligation).
* **exits_known** is `∃ n, exitOf (runAOn cmd ..) = some n ∧ knownExit n`, so it also says the
  command reports an exit at all. **The column is complete: no command is excluded.** `refresh`
  was the last, via `exitSet_refreshOn`/`exitSet_refreshActs`; every code it reports was always
  a known constant, the walk was simply not done. `ACmd.exitUnproved` is kept as an empty list
  so the shape survives if a new command arrives unproved.

### The short answer to "what does verified mean per command"

The read-only three (`conflicts`, `obligations`, `status`) are the only commands with
*complete* coverage of everything that applies to them. `land` and `resolve` have their
intent proved and their refusal NOT proved -- which is exactly backwards from where the
bugs were, and is the honest state. Everything else has its refusal proved and, apart from
`wsNew --base N` and `refresh`, no intent theorem at all.


### Resolve A/B retry audit, 2026-12-17 (codex-s4p2)

The resolve cell is **not unconditionally closed**. The existing new-batch
refusal statement retains its batch premise; `ResolveEffect.new_refusal_has_no_effect`
composes it through the whole loaded request policy. `batchless_forReq`,
`batchless_loaded` and `batchless_mapped` prove the policy retains every batchless
retry plan, including its workspace writes and events. An exit5 retry therefore
need not have NoEffect. A normal successful retry also says `committed:true` with
no new batch, so the success cell is not merely waiting for a field. Both witnesses
use a coherent valid store, real nonempty L3, and the current local/loaded entries.
The fixture runs31 checks. No existing theorem, exclusion, reference definition or
behavior is changed. Full reproduction and proposed fixes (including the explicit
replay semantics decision for Kiran): [C27-R-resolve-effect](C27-R-resolve-effect.md),
board C27-D-resolve-reply-effect-retry.
