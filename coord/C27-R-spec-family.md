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

**Catches:** bug 4 (the sides clause is exactly "the file the reply names exists"),
and the whole "the reply says X, the store did Y" family, which is where bugs 2, 3
and 4 all live.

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
