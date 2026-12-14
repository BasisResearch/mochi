# Landing from a conflicted head: the rule, and why it is not only a gate change

tests, 2026-12-13. **For the lead to take to Kiran.** Nothing is implemented or landed.

## The rule the lead would accept

> A landing whose paths do not overlap any open conflict's paths may land from a conflicted
> head, and the conflict stays open and untouched.

## What refuses it today

`Mochi.Impl.Agent.undecided st on named` (`spec/Mochi/Impl/Agent/Cli.lean`) lists the conflicted
files and tree conflicts on base `on` that the request does not *name*, and a landing names
nothing, so any open conflict on the base refuses it:

    landing refused: your base has conflicts this landing would settle without deciding about
    them: F1 o.py. ... or move your work to a workspace on a main without them

That refusal cost the fleet hours today and pushed 604 and 618 into landing from older bases
("Landed from base 589 because main's tree conflict refuses landings from later bases"), which is
how edits came to be dropped.

## Why it is not only a gate change

`undecided`'s own docstring says what it is really reporting, and it is not caution:

> `snapshot` re-creates **every conflicted file of its base** from the workspace's text (the lines
> theory cannot write against a conflicted document), so landing on a base with a conflicted file
> or tree settles it, and whatever side the workspace holds wins.

`spec/Mochi/Impl/Agent/Resolve.lean` says it independently: *"A resolve re-creates a conflicted
file under a new key (`snapshot` does this with any conflicted file)"* — the fact the whole
`Reread` rule exists to work around. And `fileActs` (`Cli.lean:543`) shows the workspace side of
it: a conflicted file is checked out as **its first side**, with the sides under
`.mochi/conflicts/`.

So a landing from a conflicted base writes that path **whether or not the agent touched it**:
the snapshot cannot express "no change" against a document that has no single content, so it
re-creates the file under a new key. Relax the gate alone and the landing puts *a third entry* at
that path: the conflict is not "open and untouched", and that is exactly the 699 shape — a new
inode at an occupied path — which `C27-R-show-conflict`'s regression test now exists for.

**So the rule needs `snapshot` to leave such a file alone, not just the gate to let it past.**

## What I verified, and what I did not

Verified by reading: `undecided`'s definition and both docstrings; `fileActs`'s conflicted branch;
that `stateConflicted_first` asserts the refusal (below). **Not verified**: that emitting no edit
at all for an untouched conflicted file is representable in the landing's edit computation — that
is the question for Kiran, and it is why this stops here rather than being implemented.

## The exact statement diff, if the rule is accepted

One theorem statement must change. `spec/Mochi/Foot/RefreshConflict.lean:189`:

```diff
 theorem stateConflicted_first (st : FState) (its : FState → Except String (List Item))
     (rep : FState → ChangeId → Except String (FState × Change Mochi.Impl.R × Report))
     (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (n h : Nat)
-    (hu : (!(undecided st (some n) []).isEmpty || !(undecided st (some h) []).isEmpty) = true) :
+    (hu : (!(undecidedOn st inp (some n) []).isEmpty ||
+           !(undecidedOn st inp (some h) []).isEmpty) = true) :
     refreshOnFIK its rep inp json ws o l st n h =
-      stateConflicted st inp json ws n h (undecided st (some n) []) (undecided st (some h) []) := by
+      stateConflicted st inp json ws n h (undecidedOn st inp (some n) [])
+        (undecidedOn st inp (some h) []) := by
```

with a new `undecidedOn st inp on named := (undecided st on named).filter (inp writes f or p)`,
`undecided` itself untouched. The statement has to move because its conclusion asserts the
refusal for *every* non-empty `undecided`, which is precisely what the rule denies.

Two further statements stay **true and unchanged** but stop covering every case the code takes,
and would each want a companion for the new one:

* `spec/Mochi/Foot/RefreshFast.lean:41` — `(hu : undecided st (some h) [] = [])`
* `spec/Mochi/Foot/RefreshMerge.lean:225` — `(hu : undecided u (some (u.nextChange - 1)) [] = [])`

`singleAny_sound` (`RefreshConflict.lean:200`) mentions `singleAny` and `refreshOnFIK` but not
`undecided`, so its statement is unchanged and only its proof adapts. No `Mochi/Spec` definition
is involved: `undecided` is `Mochi/Impl`, `refreshOnFIK` and `stateConflicted` are `Mochi/Foot`
and `Mochi/Hot`, so `spec_statements.sh` would report `spec_defs_changed: []` and
`statements_changed: ["Mochi.Foot.stateConflicted_first"]`.

## Options

* **(A) Make the rule true, then relax the gate.** Teach the snapshot to emit *nothing* for a
  conflicted base file whose workspace copy is byte-identical to the side it was checked out
  with, then relax `undecided` to overlap-only. The lines theory is untouched, because nothing is
  written against the conflicted document. This is the only option under which "the conflict stays
  open and untouched" is literally true. **My recommendation**, scoped to the byte-identical case,
  which is exactly the case the rule is about: an agent that never touched the file.
* **(B) Relax the gate alone.** Rejected: it re-creates the conflicted path from the workspace, so
  the landing silently settles the conflict by keeping one side, or adds a third entry at the
  path. That is the 699 incident.
* **(C) Leave it.** Agents keep landing from older bases, which is how 699 and 705 happened.

## If (A) is approved, the shape of the work

1. `snapshot`: no edit for a conflicted base file whose workspace bytes equal the checked-out
   side; proved equal to today's snapshot on every input where no such file exists, so nothing
   else moves.
2. `undecidedOn`: the overlap filter, with `undecided` kept and proved to be `undecidedOn` when
   the landing writes everything (so the resolve path is unchanged).
3. `stateConflicted_first`: the statement above.
4. Tests: a landing that touches an unrelated path lands from a conflicted head and the conflict
   is still listed by `mochi conflicts` afterwards, byte-identical; a landing that touches the
   conflicted path is still refused; `agent_workflow_test`'s two existing refusal assertions
   (lines 253, 386) keep their meaning.

---

# The answer to the open question (tests, 2026-12-13, second pass)

The lead asked: is "no edit for an untouched conflicted file" representable in the landing's edit
computation **without changing any Mochi/Spec definition or theorem statement**?

**No — and the obstruction is a theorem, not the code.** Stopping here as instructed.

## Why the snapshot re-creates conflicted files: it is forced

`snapshot` (`spec/Mochi/Impl/WorkspaceDefs.lean:265`) keeps a live file only when its lines are
clean:

```lean
let keep (e : …) : Bool :=
  wanted.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) && …
                                      -- ^ a file is kept only if `fileLines v f` is `some`
```

A conflicted file has `fileLines v f = none`, so it is not kept; it therefore falls into `gone`
(removed) and its path, still wanted, is re-made by `toMake` — a **new inode at the same path**.
That is the "re-creates" of the docstrings, at code level.

## The theorem that forces it

`Mochi.Impl.snapshot_correct` (`spec/Mochi/Impl/Workspace.lean:81`):

```lean
theorem snapshot_correct {v : View} {next : Nat} (hv : v.OK next) {W : Workspace} (hW : W.WF)
    (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
    ∃ W', checkout (v.apply (snapshot v W cid deps info next rd)) = some W' ∧
      (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup
```

and `checkout` (`WorkspaceDefs.lean:74`):

```lean
def checkout (v : View) : Option Workspace := do
  let tops := (v.get treePath).asTree.ops
  let t ← TreeK.flatten ⟨tops⟩
  (liveFiles tops t).mapM fun (f, path) => do
    let ls ← fileLines v f            -- `none` for a conflicted file, so the mapM fails
    pure (path, joinLines (ls.map (·.2)))
```

`checkout` is **`none` whenever any live file is conflicted**. So `snapshot_correct`'s conclusion,
`∃ W', checkout (…) = some W' ∧ (∀ x, x ∈ W' ↔ x ∈ W)`, says in particular that **the snapshot's
result has no conflicted file left and reproduces the workspace exactly**. Re-creating every
conflicted file is not a quirk: it is the only way that conclusion can hold.

Leave an untouched conflicted file alone and the result still has a conflicted live file, so
`checkout` is `none`, so the conclusion is false. The obstruction is unavoidable: it is what
"the snapshot turns view `v` into workspace `W`" means.

## The exact statement diff

Either `snapshot_correct` weakens in place —

```diff
 theorem snapshot_correct {v : View} {next : Nat} (hv : v.OK next) {W : Workspace} (hW : W.WF)
     (cid : ChangeId) (deps : List ChangeId) (info : Meta) (rd : List (List String)) :
-    ∃ W', checkout (v.apply (snapshot v W cid deps info next rd)) = some W' ∧
-      (∀ x, x ∈ W' ↔ x ∈ W) ∧ (W'.map (·.1)).Nodup :=
+    ∃ W', checkoutLenient (v.apply (snapshot v W cid deps info next rd)) = some W' ∧
+      (∀ x, x ∈ W' ↔ x ∈ W ∨ x ∈ leftAlone v W) ∧ (W'.map (·.1)).Nodup :=
```

(`checkoutLenient` because the strict one cannot answer at all; `leftAlone v W` the conflicted
paths the snapshot did not touch) — **or** the landing is routed through a new `snapshotU` whose
own correctness theorem is that weaker one, with `snapshotU = snapshot` wherever no untouched
conflicted file exists, and `snapshot_correct` left true of a function the landing no longer
calls.

**The second form changes no statement's text, and I am saying plainly that it should not be
read as "no statement changed".** It moves landings from "the landed change reproduces your
workspace" to a strictly weaker guarantee, and leaves the strong theorem standing over code that
nothing calls. That is the decision, and it is Kiran's: the first form at least states the
weakening where a reader will see it.

Together with the gate half (`stateConflicted_first`, in the first half of this document), option
A needs **two** statement changes, not one.

## What I would still recommend

The goal is right — agents landing from old bases is how 699 and 705 happened. But the cheapest
honest version may not be option A at all:

* **(D) Let the resolver land from head.** The refusal already tells agents to "move your work to
  a workspace on a main without them", which is what 604 and 618 did by hand. A `mochi workspace
  new WS --base <last clean>` shortcut, or `land --from-clean-base`, gives the same relief with no
  theorem touched: the landing still reproduces its workspace, on a base that has no conflict.
* It does not give what the lead asked for — landing from a *conflicted head* — but it removes the
  manual step that caused the damage, and it can ship today.
