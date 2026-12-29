import Mochi.Impl.Agent.Cli

/-! # What a command did, as opposed to what it said

C27-R-spec-family, S0 and C6. The audit (coord/C27-R-bug-audit.md) found that three
of four correctness bugs in one day were places where no statement existed to prove:
Mochi proves a great deal about a planner's reply and about the store separately, and
almost nothing about the two agreeing. This file names the effect side, so the rest of
the family can be stated against it.

`Action` (`Impl/Cli.lean:142`) is the whole effect surface. `append` reaches the store,
`write` and `rmtree` reach the workspace, `appendAfter` reaches the event log, and
`out`/`err`/`exit` are the reply alone. `mkdir` is deliberately not an effect here: it
creates a directory for a `write` that the same list carries, and counting it would
make "no effect" false for commands that refuse after preparing a path. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- The store appends of an action list, by file. -/
def appendsOf (acts : List Action) : List (String × Bytes) :=
  acts.filterMap fun a => match a with | .append f b => some (f, b) | _ => none

/-- The workspace writes of an action list, by file. -/
def writesOf (acts : List Action) : List (String × Bytes) :=
  acts.filterMap fun a => match a with | .write f b => some (f, b) | _ => none

/-- The workspace removals of an action list. -/
def rmtreesOf (acts : List Action) : List String :=
  acts.filterMap fun a => match a with | .rmtree d => some d | _ => none

/-- The event-log appends of an action list, by file. -/
def eventsOf (acts : List Action) : List (String × Bytes) :=
  acts.filterMap fun a => match a with | .appendAfter f b => some (f, b) | _ => none

/-- A command changed nothing outside its own reply.

Stated on the actions rather than on `Crash.batchOf`, on purpose: `batchOf` answers
`none` both for "no appends" and for "appends that are not whole frames"
(`Crash/Cli.lean:374`), so `batch = none` is not the same claim as "wrote nothing". -/
def NoEffect (acts : List Action) : Prop :=
  appendsOf acts = [] ∧ writesOf acts = [] ∧ rmtreesOf acts = [] ∧ eventsOf acts = []

/-- No `append` anywhere means no append to any particular file. -/
theorem appends_nil_file {acts : List Action} (h : appendsOf acts = []) (f : String) :
    (acts.filterMap fun a => match a with
      | .append g b => if g = f then some b else none | _ => none) = [] := by
  rw [List.filterMap_eq_nil_iff]
  rw [appendsOf, List.filterMap_eq_nil_iff] at h
  intro a ha
  have := h a ha
  cases a <;> simp_all

/-- The commands that only read: they answer from the state and touch nothing. -/
def ACmd.isRead : ACmd → Bool
  | .conflicts _ | .obligations _ | .status _ _ => true
  | _ => false

/-- The exits a refusal uses. Named positively rather than as "anything but ok and
flagged", because `exitOpen` is a SUCCESS that carries news: `conflicts` and
`obligations` return it from a reply whose own field is `("ok", .bool true)`
(`Impl/Agent/Cli.lean:866`, `:2109`). Excluding only ok and flagged would make the
refusal theorem true of those two for the wrong reason, and would break silently for
the first command that both reports open items and writes. -/
def refusalCode (n : Nat) : Bool :=
  n == exitFailed || n == exitUsage || n == exitUnresolved

theorem refusalCode_not_ok {n : Nat} (h : refusalCode n = true) : n ≠ exitOk := by
  intro hn
  subst hn
  simp [refusalCode, exitOk, exitFlagged, exitFailed, exitUsage, exitUnresolved] at h

theorem refusalCode_not_flagged {n : Nat} (h : refusalCode n = true) : n ≠ exitFlagged := by
  intro hn
  subst hn
  simp [refusalCode, exitOk, exitFlagged, exitFailed, exitUsage, exitUnresolved] at h

/-- An action that is only a reply: it reaches neither store, workspace nor log. -/
def replyOnly : Action -> Bool
  | .out _ | .err _ | .exit _ => true
  | _ => false

theorem noEffect_of_replyOnly {acts : List Action} (h : acts.all replyOnly = true) :
    NoEffect acts := by
  rw [List.all_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [appendsOf, writesOf, rmtreesOf, eventsOf, List.filterMap_eq_nil_iff] <;>
    intro a ha <;> (have hr := h a ha; cases a <;> simp_all [replyOnly])

theorem failA_replyOnly (json : Bool) (msg : String) :
    (failA json msg).all replyOnly = true := by
  cases json <;> simp [failA, outJ, replyOnly]

/-- A read's reply is built from `outJ`, `say` and `failA`, so every action in it is
`out`, `err` or `exit`. Proved by casing on the ACTION rather than on each reply's
appended pieces: for the six effect constructors, membership in a list of `out`s is
already absurd, which avoids chasing how many pieces a particular reply appends. -/
theorem conflictsActs_replyOnly (json : Bool) (st : FState) :
    (conflictsActs json st).all replyOnly = true := by
  cases json <;>
    (rw [List.all_eq_true]
     intro x hx
     cases x <;> try rfl
     all_goals
       (exfalso; revert hx; unfold conflictsActs
        repeat' split
        all_goals simp [outJ, say, failA]))

/-- `split` cannot reach an `ite` that sits inside a membership hypothesis, and this
project has no Mathlib, so there is no `split_ifs`. These two combinators are what the
reply lemmas below are built from instead: a reply is a tree of `ite`s, `++` and `map`
over `outJ`/`say`/`failA`, and each node has a rule. -/
theorem all_ite {α : Type} {c : Prop} [Decidable c] {l₁ l₂ : List α} {p : α → Bool}
    (h₁ : l₁.all p = true) (h₂ : l₂.all p = true) :
    (if c then l₁ else l₂).all p = true := by
  by_cases hc : c <;> simp [hc, h₁, h₂]

theorem all_map_replyOnly {α : Type} (l : List α) (f : α → Action)
    (h : ∀ x, replyOnly (f x) = true) : (l.map f).all replyOnly = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
  exact h x

theorem obligationsActs_replyOnly (json : Bool) (st : FState) :
    (obligationsActs json st).all replyOnly = true := by
  unfold obligationsActs
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨?_, by simp [replyOnly]⟩
  refine all_ite (by simp [outJ, replyOnly]) (all_ite (by simp [say, replyOnly]) ?_)
  exact all_map_replyOnly _ _ (fun x => by simp [say, replyOnly])

theorem statusActs_replyOnly (json : Bool) (ws : String) (inp : Input) (st : FState) :
    (statusActs json ws inp st).all replyOnly = true := by
  unfold statusActs
  split
  · exact failA_replyOnly json _
  · exact failA_replyOnly json _
  · split
    · exact failA_replyOnly json _
    · rw [List.all_append, Bool.and_eq_true]
      refine ⟨?_, by simp [replyOnly]⟩
      refine all_ite (by simp [outJ, replyOnly]) (all_ite (by simp [say, replyOnly]) ?_)
      repeat rw [List.all_append, Bool.and_eq_true]
      refine ⟨⟨⟨⟨by simp [say, replyOnly], ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        exact all_map_replyOnly _ _ (fun p => by simp [say, replyOnly])

/-- **C6: a read answers from the state and touches nothing.** `conflicts`,
`obligations` and `status` build their replies from `outJ`, `say` and `failA` only --
no `append`, `write`, `rmtree` or `appendAfter`. Stated on `runAOn`, the whole command
(S0a: fuzz finding 1 is what happens when a statement's subject is an inner function),
so the optimised planners inherit it through the existing `runAOn*_eq` chain, and it
discharges three of the refusal theorem's ten cases. -/
theorem reads_have_no_effect (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hr : ACmd.isRead cmd = true) : NoEffect (runAOn cmd inp o l st) := by
  refine noEffect_of_replyOnly ?_
  cases cmd with
  | conflicts j => exact conflictsActs_replyOnly _ _
  | obligations j => exact obligationsActs_replyOnly _ _
  | status ws j => exact statusActs_replyOnly _ _ _ _
  | _ => simp [ACmd.isRead] at hr

/-! ## A: a refusal has no effect

A census of `runAOn` for the shape `noOut json X ++ failA ..` -- an append already in
the list, then a refusal appended after it -- found ten sites, of which six are safe and
four are not. The six safe ones are guarded by `!snapAppends ..`, which is the claim
that nothing was appended, so the refusal that follows carries no effect. The four
unsafe ones append and then refuse:

* `Cli.lean:2094`  `headWorkspace`'s multi-head `.error` path -- `workspace new`
* `Cli.lean:2129`  `noteWith`'s `.error` path -- `claim` and `release`
* `Cli.lean:2132`  `noteWith`'s `h ≠ want` path -- `claim` and `release`
* `Cli.lean:2559`  `refreshActs`'s `.error` path -- `refresh`

and `refresh` additionally has fuzz finding 1's main case, where `refreshOn`'s five
`failA` paths and its `refuseOpen` path all follow the merge append. `resolve` fails A
for a different reason: `resolveExtra` (`Cli.lean:2077`) returns `exitUnresolved` while
`landChecked` keeps the batch, which is C27-R-bug-audit's bug 3 -- 1176 fixed that in
the daemon and client wrappers (`Remote.ResolveAtomic`) and deliberately left this
reference planner intact.

So A is stated with those five constructors excluded BY NAME rather than weakened. The
exclusion list is itself the finding: it is a machine-checked census of where the
reference planner promises "nothing was changed" and changes something. -/

/-- `exitOf` over a concatenation: the right side decides if it sets an exit, else the
left. The one fact every wrapper needs -- a batch in front of a reply cannot change the
reply's exit. -/
theorem foldExit_eq : ∀ (B : List Action) (a : Option Nat),
    B.foldl (fun r x => match x with | .exit n => some n | _ => r) a
      = (match B.foldl (fun r x => match x with | .exit n => some n | _ => r) none with
         | some k => some k | none => a) := by
  intro B
  induction B with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    match x with
    | .exit m =>
      simp only [List.foldl_cons]
      rw [ih (some m)]
      cases xs.foldl (fun r x => match x with | .exit n => some n | _ => r) none <;> rfl
    | .out _ | .err _ | .mkdir _ | .append _ _ | .write _ _ | .appendAfter _ _ | .rmtree _ =>
      simp only [List.foldl_cons]
      exact ih a

theorem exitOf_append (A B : List Action) :
    exitOf (A ++ B) = (match exitOf B with | some k => some k | none => exitOf A) := by
  simp only [exitOf, List.foldl_append]
  exact foldExit_eq B _

/-- A failed command returned exactly its diagnostic, with no batch attached. -/
def FailOrOk (json : Bool) (acts : List Action) : Prop :=
  (∃ msg, acts = failA json msg) ∨ exitOf acts = some exitOk

theorem FailOrOk.reply {json acts} (h : FailOrOk json acts) :
    acts.all replyOnly = true ∨ exitOf acts = some exitOk :=
  h.imp_left fun ⟨_, eq⟩ => eq.symm ▸ failA_replyOnly _ _

/-- A checkout always succeeds: it is the only action list `workspace new` ends with that
does not refuse. -/
theorem exitOf_checkoutActs (n : Nat) (j : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (m : Base) : exitOf (checkoutActs n j ws st v dir m) = some exitOk := by
  simp [checkoutActs, exitOf, List.foldl_append]

/-- The same with a batch in front, which is what `mergeThen` builds. -/
theorem exitOf_append_checkoutActs (A : List Action) (now : Nat) (json : Bool) (ws : String)
    (st : FState) (v : FView) (dir : String) (marker : Base) :
    exitOf (A ++ checkoutActs now json ws st v dir marker) = some exitOk := by
  rw [exitOf_append, exitOf_checkoutActs]

/-- **`headWorkspace` either refuses with the reply alone or succeeds.** The multi-head
path builds a `mergeHeads` batch before it knows whether the checkout will work, and
used to put it in the reply either way -- the `noOut ... ++ failA` shape of
C27-R-refuse-after-append. It now goes through `mergeThen`, which drops the batch unless
the continuation exits `exitOk`, so every refusing outcome is a bare `failA`. Stated as
a disjunction with no hypotheses so that `split` can take the two matches apart. -/
theorem headWorkspace_outcome (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) :
    FailOrOk json (headWorkspace inp json nm o l st) := by
  unfold headWorkspace
  split
  · exact Or.inr (exitOf_checkoutActs ..)
  · dsimp only
    split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · exact Or.inl ⟨_, rfl⟩
      · refine Or.inr ?_
        simp only [mergeThen, exitOf_checkoutActs, beq_self_eq_true, ↓reduceIte]
        exact exitOf_append_checkoutActs ..

theorem headWorkspace_replyOnly_or_ok (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) :
    (headWorkspace inp json nm o l st).all replyOnly = true
      ∨ exitOf (headWorkspace inp json nm o l st) = some exitOk :=
  (headWorkspace_outcome inp json nm o l st).reply

/-! ### The read-only view (C31-G7-head-view) -/

theorem exitOf_checkoutMark (n : Nat) (j : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (m : Marker) : exitOf (checkoutMark n j ws st v dir m) = some exitOk := by
  simp [checkoutMark, exitOf, List.foldl_append]

/-- A view either only replies or exits `exitOk`: it never lands anything, so there
is no third case. -/
theorem headView_outcome (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) :
    FailOrOk json (headView inp json nm o l st) := by
  unfold headView
  split
  · exact Or.inr (exitOf_checkoutMark ..)
  · dsimp only
    split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (exitOf_checkoutMark ..)

theorem headView_replyOnly_or_ok (inp : Input) (json : Bool) (nm : String)
    (o l : Bytes) (st : FState) :
    (headView inp json nm o l st).all replyOnly = true
      ∨ exitOf (headView inp json nm o l st) = some exitOk :=
  (headView_outcome inp json nm o l st).reply

/-- Three trailing actions rather than one or two (`CliProof.exitOf_append_exit`,
`exitOf_append_exit2`): the shape `noteWith` ends with, a line of output, the event and
the exit. -/
theorem exitOf_append_exit3 (acts : List Action) (a b : Action) (k : Nat) :
    exitOf (acts ++ [a, b, .exit k]) = some k := by
  unfold exitOf; simp [List.foldl_append]

/-- **`noteWith` either refuses with the reply alone or succeeds**, the same shape as
`headWorkspace_replyOnly_or_ok` and for the same reason: all three of its refusals --
the bad batch, the reload error and the "not {kind}ed after landing" internal error --
return a bare `failA` and drop the `mergeHeads` batch they had built. The `intent` is
generalised away first because it is an `if` on `kind` that `split` would otherwise take
apart before the one that matters. -/
theorem noteWith_outcome (inp : Input) (json : Bool) (o l : Bytes)
    (a kind ob : String) (want : Option String) :
    FailOrOk json (noteWith inp json o l a kind ob want) := by
  unfold noteWith
  dsimp only
  generalize (if kind = "claim" then claimIntent ob else releaseIntent ob) = intent
  split
  · exact Or.inl ⟨_, rfl⟩
  · split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (exitOf_append_exit3 ..)

theorem noteWith_replyOnly_or_ok (inp : Input) (json : Bool) (o l : Bytes)
    (a kind ob : String) (want : Option String) :
    (noteWith inp json o l a kind ob want).all replyOnly = true
      ∨ exitOf (noteWith inp json o l a kind ob want) = some exitOk :=
  (noteWith_outcome inp json o l a kind ob want).reply

/-- `claim` adds one refusal of its own (another agent holds it) and one success that
never reaches the store at all (this agent already holds it, so it only prints). -/
theorem claimActs_replyOnly_or_ok (inp : Input) (json : Bool) (o l : Bytes) (st : FState)
    (ob a : String) :
    (claimActs inp json o l st ob a).all replyOnly = true
      ∨ exitOf (claimActs inp json o l st ob a) = some exitOk := by
  unfold claimActs
  split
  · exact Or.inl (failA_replyOnly _ _)
  · split
    · exact Or.inl (by by_cases hj : json <;> simp [hj, replyOnly, outJ, say])
    · exact Or.inl (failA_replyOnly _ _)
  · exact noteWith_replyOnly_or_ok ..

/-- `release` refuses in three ways and otherwise goes through `noteWith`. -/
theorem releaseActs_replyOnly_or_ok (inp : Input) (json : Bool) (o l : Bytes) (st : FState)
    (ob a : String) :
    (releaseActs inp json o l st ob a).all replyOnly = true
      ∨ exitOf (releaseActs inp json o l st ob a) = some exitOk := by
  unfold releaseActs
  split
  · split
    · exact noteWith_replyOnly_or_ok ..
    · exact Or.inl (failA_replyOnly _ _)
  · exact Or.inl (failA_replyOnly _ _)
  · exact Or.inl (failA_replyOnly _ _)

/-- The constructors this proof excludes. Deliberately CONSERVATIVE: excluding a
constructor only strengthens A's hypothesis, so over-excluding is safe and
under-excluding would not be. **`wsNew` came off the list at base 1453**: `headWorkspace`
has adopted `mergeThen` (Cli.lean:2104), which drops the merge batch unless the
continuation exits `exitOk`, so the three internal-error paths that used to refuse while
keeping the merge are now bare `failA`s -- see `headWorkspace_replyOnly_or_ok`. **`claim` and `release` came off at base 1463**: both go
through `noteWith`, whose three refusals drop the batch the same way
(`noteWith_replyOnly_or_ok`). The tactical obstacle that had held those two up was not
`set ... with` after all -- it is that `split` cannot see through a `let`, so `dsimp only`
has to zeta-reduce first, and then the `intent` conditional has to be generalised away so
that `split` reaches the refusal it is aimed at rather than that one. **`refresh` came off at base 1475**: `refreshActs` adopted `mergeThen` in 1356, so
`refreshOn`'s five `failA` paths and its `refuseOpen` path no longer carry the merge batch,
and `refresh_refusal_prints` shows every exit but `exitOk` prints only. `resolve` stays for the separate reason that `resolveExtra` returns `exitUnresolved`
while `landChecked` keeps the batch (audit bug 3). That is deliberate and it is now
documented rather than bare: 1176 fixed it in the transaction wrapper and left this
reference planner unguarded on purpose, so **A for `resolve` is proved where production
runs it** -- `Remote.ResolveRefusal.resolve_refusal_has_no_effect` -- and the exclusion
here records that the REFERENCE planner, the thing every twin is proved equal to, still
commits on a refusal. Fixing it here would have to change every twin in the same landing.
Narrowing this list further is C27-R-refuse-after-append. -/
def ACmd.refusalCommits : ACmd → Bool
  | .resolve .. => true    -- Cli.lean:2077, audit bug 3; fixed only in the wrappers
  | _ => false

/-- The shape `snapAppends` accepts: exactly three actions, the object append, the log
append and the line of output. Used to show a successful batch is exactly three long,
so that taking three of a longer list returns the batch itself. -/
theorem snapAppends_eq {acts : List Action} (h : snapAppends acts = true) :
    ∃ x y z, acts = [.append objFile x, .append logFile y, .out z] := by
  match acts, h with
  | [.append f x, .append g y, .out z], h =>
    simp only [snapAppends, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨x, y, z, by rw [h.1, h.2]⟩

set_option maxHeartbeats 1000000 in
/-- **A `doSnapshot` that succeeded emits exactly the batch.** Its one `pure` carries
`[.append objFile .., .append logFile .., say ..]` and every other path throws, so a
successful snapshot always satisfies `snapAppends`. -/
theorem doSnapshot_acts {st s : FState} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action}
    (h : st.doSnapshot W on ag it rd = .ok (s, acts)) :
    snapAppends acts = true := by
  cases on with
  | none =>
    unfold FState.doSnapshot at h
    simp only [pure, Except.pure, bind, Except.bind, Option.isNone_none, ite_true] at h
    repeat' split at h
    all_goals (first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         simp [snapAppends, say])
      | simp at h)
  | some i =>
    unfold FState.doSnapshot at h
    simp only [pure, Except.pure, bind, Except.bind, Option.isNone_some,
      Bool.false_eq_true, ite_false] at h
    repeat' split at h
    all_goals (first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         simp [snapAppends, say])
      | simp at h)

/-- **A snapshot run either emits its batch or touches the store not at all.** The three
paths that are not a successful `doSnapshot` -- an unloadable store, a workspace that is
not well formed, and a `doSnapshot` that threw -- are each a single `.err`. -/
theorem run_snapshot_appends_or_none (dir : String) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) (o l : Bytes) (files : List (List String × Bytes)) :
    snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true
      ∨ appendsOf (Fast.run (.snapshot dir on ag it rd) o l files) = [] := by
  unfold Fast.run
  dsimp only
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · split
      · exact Or.inl (doSnapshot_acts (by assumption))
      · exact Or.inr rfl

/-- **The lemma `refusalUnproved` was waiting for: the fourth `noOut ... ++ failA` site is
sound.** `landWithP` (Cli.lean:1472) is the one refusal in the planner that still puts its
batch in the reply -- `mergeThen` was applied to the other three -- and it is safe for a
different reason: when its guard fires there is no batch to put. A `landStore` whose first
three actions are not the batch has no appends at all, because `Fast.run (.snapshot ..)`
emits either exactly the batch or a bare `.err`, and a successful batch is exactly three
long, so taking three of the longer success list still satisfies `snapAppends`. -/
theorem landStore_refusal_no_appends (o l : Bytes) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (hg : snapAppends ((landStore o l files dir ag it rd on cid).take 3) = false) :
    appendsOf (landStore o l files dir ag it rd on cid) = [] := by
  unfold landStore at hg ⊢
  dsimp only at hg ⊢
  by_cases hq : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = true
  · obtain ⟨x, y, z, he⟩ := snapAppends_eq hq
    rw [hq] at hg
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
    rw [he] at hg
    simp [snapAppends] at hg
  · have hf : snapAppends (Fast.run (.snapshot dir on ag it rd) o l files) = false := by
      simpa using hq
    rw [hf]
    simp only [Bool.not_false, ↓reduceIte]
    rcases run_snapshot_appends_or_none dir on ag it rd o l files with hs | hn
    · exact absurd hs (by rw [hf]; simp)
    · exact hn

/-- `land` is listed apart from the refusals above: **believed true, proof outstanding**,
not false.

**CORRECTION (tests, 2026-12-15).** This note used to say what remained was "the
command-level assembly", and that was wrong. The assembly is cheap, and most of it is
done: `landStore_refusal_no_appends` and `landStore_refusal_replyOnly` settle the guard's
own refusal, and every other leaf is either a bare `failA` or a path whose exit cannot be
a `refusalCode` at all -- the retry and success replies take `max` over `landExit` (0 or
3) and `land`'s extras (`exitOk`), so they report `exitOk` or `exitFlagged` and A's
hypothesis is vacuous there.

What is actually left is ONE STORE-LEVEL OBLIGATION. On the path where the batch
succeeded, `landWithP` hands `reportData d2.objs d2.log cid` to the reply, and
`reportData` has three error cases (`FState.load` failing, "change {cid} is not the last
landing", "change {cid} is missing", `Cli.lean:344`/`:369`). On that branch the reply is
`noOut json sa ++ failA json e` -- appends present, exit `exitFailed` -- and
`landChecked`'s recogniser does not drop it, because the landing really did happen so
`priorLandingW` finds it. It is NOT a bug: `o`/`l` must have loaded for the batch to exist
at all, appending a valid submit/land record keeps the store loadable (`load_append`), and
`doSnapshot` with `on = none` lands `cid` while `landStore`'s `.merge cid` lands it when
`on` is `some i`, so `main`'s last IS `cid`. But none of that is proved here, and until it
is, A for `land` is not closed. The obligation is a store lemma, not a planner one, which
is why it is called out separately rather than left as "assembly". -/
def ACmd.refusalUnproved : ACmd → Bool
  | .land .. => true
  | _ => false

/-- The inner step: whatever `refreshOn` answers, it is the reply alone or it succeeds. Its
five `failA` paths, its `refuseOpen` path and its conflicts reply are out, err and exit only;
its two success paths (the no-edits sync and the moved workspace) both end in `.exit exitOk`.

The branch analysis runs on a HYPOTHESIS (`generalize`, then `split at`) rather than on the
goal: the goal names the action list twice, once per disjunct, and `split` reduces only the
first occurrence, so splitting the goal leaves the second copy unreduced at every leaf. -/
theorem refreshOn_replyOnly_or_ok (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) (n h : ChangeId) :
    (refreshOn inp json ws o l st n h).all replyOnly = true
      ∨ exitOf (refreshOn inp json ws o l st n h) = some exitOk := by
  have hexit2 : ∀ (acts : List Action) (a : Action) (k : Nat),
      exitOf (acts ++ [a, .exit k]) = some k := by
    intro acts a k; unfold exitOf; simp [List.foldl_append]
  generalize hG : refreshOn inp json ws o l st n h = A
  unfold refreshOn conflictedOn at hG
  dsimp only at hG
  try dsimp only at hG
  split at hG
  · try dsimp only at hG
    split at hG
    · try dsimp only at hG
      split at hG
      · try dsimp only at hG
        subst hG; exact Or.inl (by cases json <;> simp [refuseOpen, outJ, replyOnly])
      · try dsimp only at hG
        subst hG; exact Or.inl (failA_replyOnly _ _)
    · try dsimp only at hG
      split at hG
      · try dsimp only at hG
        subst hG; exact Or.inl (failA_replyOnly _ _)
      · try dsimp only at hG
        subst hG; exact Or.inr (hexit2 _ _ _)
  · try dsimp only at hG
    split at hG
    · try dsimp only at hG
      subst hG; exact Or.inl (failA_replyOnly _ _)
    · try dsimp only at hG
      split at hG
      · try dsimp only at hG
        subst hG; exact Or.inl (failA_replyOnly _ _)
      · try dsimp only at hG
        split at hG
        · try dsimp only at hG
          subst hG
          exact Or.inl (by
            cases json <;>
              simp [replyOnly, outJ, say, List.all_map, List.all_append, Function.comp_def])
        · try dsimp only at hG
          split at hG
          · try dsimp only at hG
            subst hG; exact Or.inl (failA_replyOnly _ _)
          · try dsimp only at hG
            subst hG; exact Or.inr (hexit2 _ _ _)

/-- **A refused `mochi refresh` either refuses with the reply alone or succeeds**, the same
shape and for the same reason as `headWorkspace_replyOnly_or_ok` and
`noteWith_replyOnly_or_ok`: since 1356 `refreshActs` wraps the multi-head merge batch in
`mergeThen`, which drops the batch unless the inner step exits `exitOk`, so every refusal is
a bare `failA`, a `refuseOpen` or the conflicts reply -- each of them out, err and exit only.

`Impl/Agent/CliProof.lean` carries the same fact in the `printB` vocabulary
(`refresh_refusal_prints`, `refresh_refusal_no_effect`) but it IMPORTS this module, so the
two cannot share a proof until the refusal family lives in one place; the generic steps are
local `have`s here rather than new names for that reason (C27-R-refuse-after-append). -/
theorem refreshActs_replyOnly_or_ok (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (st : FState) :
    (refreshActs inp json ws o l st).all replyOnly = true
      ∨ exitOf (refreshActs inp json ws o l st) = some exitOk := by
  have key : ∀ (B : List Action) (e : Option Nat) (k : Nat),
      B.foldl (fun e a => match a with | .exit k => some k | _ => e) none = some k →
      B.foldl (fun e a => match a with | .exit k => some k | _ => e) e = some k := by
    intro B
    induction B with
    | nil => intro e k h; exact absurd h (by simp)
    | cons a B ih =>
      intro e k h
      cases a <;> simp only [List.foldl_cons] at h ⊢
      case exit m => exact h
      all_goals exact ih e k h
  have hright : ∀ (A B : List Action) (k : Nat),
      exitOf B = some k → exitOf (A ++ B) = some k := by
    intro A B k h
    unfold exitOf at h ⊢
    rw [List.foldl_append]
    exact key B _ k h
  have hmerge : ∀ (j : Bool) (a1 r : List Action),
      (r.all replyOnly = true ∨ exitOf r = some exitOk) →
      (mergeThen j a1 r).all replyOnly = true ∨ exitOf (mergeThen j a1 r) = some exitOk := by
    intro j a1 r hr
    unfold mergeThen
    by_cases he : (exitOf r == some exitOk) = true
    · rw [if_pos he]
      exact Or.inr (hright _ _ _ (by simpa using he))
    · rw [if_neg he]
      rcases hr with hp | hok
      · exact Or.inl hp
      · exact absurd (by simpa using hok) he
  generalize hG : refreshActs inp json ws o l st = A
  unfold refreshActs at hG
  dsimp only at hG
  split at hG
  · subst hG; exact Or.inl (failA_replyOnly _ _)
  split at hG
  · subst hG; exact Or.inl (failA_replyOnly _ _)
  · subst hG; exact Or.inl (failA_replyOnly _ _)
  · split at hG
    · subst hG; exact Or.inl (failA_replyOnly _ _)
    · split at hG
      · subst hG; exact refreshOn_replyOnly_or_ok inp json ws o l st _ _
      · split at hG
        · subst hG; exact Or.inl (failA_replyOnly _ _)
        · split at hG
          · subst hG; exact Or.inl (failA_replyOnly _ _)
          · subst hG
            exact hmerge _ _ _ (refreshOn_replyOnly_or_ok inp json ws _ _ _ _ _)

/-- The original unrestricted-state helper, retained to preserve the existing
`refusal_claims_nothing` statement. The approved public A, with its load equation
and without `refusalUnproved`, is in `LandRefusalCoherent.lean`.

**A: a refusal has no effect.** Any exit in `refusalCode` -- `exitFailed`,
`exitUsage`, `exitUnresolved`, and deliberately not `exitOpen`, which `conflicts` and
`obligations` return from a successful read -- leaves no store append, no workspace
write, no removal and no event. Stated on `runAOn`, the whole command (S0a). -/
theorem refusal_has_no_effect_of_unproved (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hc : ACmd.refusalCommits cmd = false) (hu : ACmd.refusalUnproved cmd = false)
    (n : Nat) (hx : exitOf (runAOn cmd inp o l st) = some n) (hr : refusalCode n = true) :
    NoEffect (runAOn cmd inp o l st) := by
  cases cmd with
  | conflicts j => exact reads_have_no_effect _ inp o l st rfl
  | obligations j => exact reads_have_no_effect _ inp o l st rfl
  | status ws j => exact reads_have_no_effect _ inp o l st rfl
  | wsRm nm j =>
    by_cases h1 : (!validWsName nm) = true
    · simp only [runAOn, h1, ↓reduceIte]
      exact noEffect_of_replyOnly (failA_replyOnly _ _)
    · by_cases h2 : inp.base.isEmpty = true
      · simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact noEffect_of_replyOnly (failA_replyOnly _ _)
      · -- the success branch removes the workspace, but it exits `exitOk`, which
        -- `refusalCode` excludes, so `hr` rules this branch out
        exfalso
        simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte, exitOf] at hx
        exact refusalCode_not_ok hr (by simpa using hx.symm)
  | wsNew nm at_ j =>
    by_cases h1 : (!validWsName nm) = true
    · simp only [runAOn, h1, ↓reduceIte]
      exact noEffect_of_replyOnly (failA_replyOnly _ _)
    · by_cases h2 : (!inp.files.isEmpty || !inp.base.isEmpty) = true
      · simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact noEffect_of_replyOnly (failA_replyOnly _ _)
      · cases at_ with
        | some i =>
          by_cases h3 : st.mainSet.contains i = true
          · -- a checkout of a landed change: it exits `exitOk`, which `refusalCode` excludes
            exfalso
            simp only [runAOn, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
              exitOf_checkoutActs] at hx
            exact refusalCode_not_ok hr (Option.some.inj hx).symm
          · simp only [runAOn, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
            exact noEffect_of_replyOnly (failA_replyOnly _ _)
        | none =>
          simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          rcases headWorkspace_replyOnly_or_ok inp j nm o l st with hp | hok
          · exact noEffect_of_replyOnly hp
          · exact absurd (Option.some.inj (hx.symm.trans hok)) (refusalCode_not_ok hr)
  | wsView nm j =>
    by_cases h1 : (!validWsName nm) = true
    · simp only [runAOn, h1, ↓reduceIte]
      exact noEffect_of_replyOnly (failA_replyOnly _ _)
    · by_cases h2 : (!inp.files.isEmpty || !inp.base.isEmpty) = true
      · simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact noEffect_of_replyOnly (failA_replyOnly _ _)
      · simp only [runAOn, h1, h2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        rcases headView_replyOnly_or_ok inp j nm o l st with hp | hok
        · exact noEffect_of_replyOnly hp
        · exact absurd (Option.some.inj (hx.symm.trans hok)) (refusalCode_not_ok hr)
  | claim ob ws j =>
    simp only [runAOn] at hx ⊢
    rcases claimActs_replyOnly_or_ok inp j o l st ob (wsId ws) with hp | hok
    · exact noEffect_of_replyOnly hp
    · exact absurd (Option.some.inj (hx.symm.trans hok)) (refusalCode_not_ok hr)
  | release ob ws j =>
    simp only [runAOn] at hx ⊢
    rcases releaseActs_replyOnly_or_ok inp j o l st ob (wsId ws) with hp | hok
    · exact noEffect_of_replyOnly hp
    · exact absurd (Option.some.inj (hx.symm.trans hok)) (refusalCode_not_ok hr)
  | refresh ws j =>
    simp only [runAOn] at hx ⊢
    rcases refreshActs_replyOnly_or_ok inp j ws o l st with hp | hok
    · exact noEffect_of_replyOnly hp
    · exact absurd (Option.some.inj (hx.symm.trans hok)) (refusalCode_not_ok hr)
  | resolve ids ws it rd j => simp [ACmd.refusalCommits] at hc
  | land ws ag it rd j => simp [ACmd.refusalUnproved] at hu

/-! ## B: the claim a reply makes, computed from the effect

B3's decision is that the claim is **derived from the effect**, never described beside
it: `claimOf` reads the action list, so a planner cannot report a landing it did not
make. Nothing here parses the reply's JSON -- that would be the degeneration B3 rules
out, another function-equals-function theorem. -/

/-- What a command's action list claims about itself, read off the actions. -/
structure Claim where
  /-- Something reached the store. -/
  committed : Bool
  /-- The workspace paths it wrote (full paths, as the actions carry them). -/
  wrote : List String
  /-- The workspace trees it removed. -/
  removed : List String
  deriving DecidableEq

/-- The claim an action list makes, **computed from its effect**. -/
def claimOf (acts : List Action) : Claim :=
  ⟨!(appendsOf acts).isEmpty, (writesOf acts).map (·.1), rmtreesOf acts⟩

theorem claimOf_committed (acts : List Action) :
    (claimOf acts).committed = !(appendsOf acts).isEmpty := rfl

/-- `appendsOf` is a `filterMap`, so it distributes over `++`. -/
theorem appendsOf_append (A B : List Action) :
    appendsOf (A ++ B) = appendsOf A ++ appendsOf B := by
  simp [appendsOf, List.filterMap_append]

/-- The batch survives `noOut` in both modes: it drops `.out`, never `.append`. -/
theorem appendsOf_noOut_batch (json : Bool) (x y : Bytes) (z : List UInt8) (rest : List Action) :
    appendsOf (noOut json ([.append objFile x, .append logFile y, .out z] ++ rest)) ≠ [] := by
  cases json <;> simp [noOut, appendsOf]

/-- **B's effect half for `land`: a landing that got past its guard really did commit.**
`claimOf` computes the claim from the action list, so this is the fact that makes the
reply's `committed` field honest rather than asserted: on the path where
`snapAppends (sa.take 3)` holds, the command's own list carries the object and log
appends, through `noOut` and whatever the reply adds after them.

The reply half needs the field itself, which cannot go in through the `extra`/`xj` hook
after all -- see the note on C27-R-spec-family: the base `extra` appears at 53 sites
across 20 files, several of them inside existing theorem statements in `Remote/`. -/
theorem land_commits_on_success (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String))
    (hg : snapAppends ((landStore o l pr.1 dir ag it rd on cid).take 3) = true) :
    (claimOf (landWithP inp json ws o l dir ag it rd on cid extra pr)).committed = true := by
  obtain ⟨x, y, z, he⟩ := snapAppends_eq hg
  have hsa := (List.take_append_drop 3 (landStore o l pr.1 dir ag it rd on cid)).symm
  rw [he] at hsa
  unfold landWithP
  dsimp only
  rw [hg]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, claimOf, appendsOf_append]
  rw [hsa]
  rcases List.exists_cons_of_ne_nil
    (appendsOf_noOut_batch json x y z ((landStore o l pr.1 dir ag it rd on cid).drop 3)) with ⟨a, as, ha⟩
  rw [ha]
  rfl


/-- A refusal claims nothing: with `A`, `NoEffect` forces every field empty. So the
reply of a refused command cannot say it landed, wrote or removed anything. -/
theorem claim_of_noEffect {acts : List Action} (h : NoEffect acts) :
    claimOf acts = ⟨false, [], []⟩ := by
  obtain ⟨ha, hw, hr, _⟩ := h
  simp only [claimOf, ha, hw, hr, List.isEmpty_nil, Bool.not_true, List.map_nil]

/-- **B for every read**: a read claims nothing, because it does nothing. The first
instance of the family's join -- what the reply may say is bounded by what happened. -/
theorem reads_claim_nothing (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hr : ACmd.isRead cmd = true) : claimOf (runAOn cmd inp o l st) = ⟨false, [], []⟩ :=
  claim_of_noEffect (reads_have_no_effect cmd inp o l st hr)

/-- **B for a refusal**: under A's hypotheses a refusing command claims nothing. -/
theorem refusal_claims_nothing (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hc : ACmd.refusalCommits cmd = false) (hu : ACmd.refusalUnproved cmd = false)
    (n : Nat) (hx : exitOf (runAOn cmd inp o l st) = some n) (hr : refusalCode n = true) :
    claimOf (runAOn cmd inp o l st) = ⟨false, [], []⟩ :=
  claim_of_noEffect (refusal_has_no_effect_of_unproved cmd inp o l st hc hu n hx hr)

#print axioms appends_nil_file
#print axioms noEffect_of_replyOnly
#print axioms failA_replyOnly
#print axioms reads_have_no_effect
#print axioms exitOf_checkoutActs
#print axioms exitOf_append_checkoutActs
#print axioms headWorkspace_replyOnly_or_ok
#print axioms exitOf_append_exit3
#print axioms noteWith_replyOnly_or_ok
#print axioms claimActs_replyOnly_or_ok
#print axioms releaseActs_replyOnly_or_ok
#print axioms snapAppends_eq
#print axioms doSnapshot_acts
#print axioms run_snapshot_appends_or_none
#print axioms landStore_refusal_no_appends
#print axioms refusal_has_no_effect_of_unproved
#print axioms claim_of_noEffect
#print axioms reads_claim_nothing
/-- **B's success half for `land`: the reply says `committed`, and the effect agrees.**
The reply's field is not an assertion the planner makes about itself -- every land reply
ends with `replyTail`, and reaching a land reply means the batch succeeded, which
`land_commits_on_success` turns into a fact about the command's OWN action list. So the
two halves of B meet on this path: a planner cannot report a landing it did not make.

This is the cell C27-R-bug-audit was really about. Bug 3 was a reply that said one thing
while the store said another; with the claim computed from the effect (`claimOf`) and the
reply's field coming from one shared tail, there is no longer a place for the two to
disagree. -/
theorem land_reply_agrees_on_committed (inp : Input) (json : Bool) (ws : String) (o l : Bytes)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × Forge.Json.J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (code : Nat)
    (hg : snapAppends ((landStore o l pr.1 dir ag it rd on cid).take 3) = true) :
    ("committed", Forge.Json.J.bool true) ∈ replyTail code
      ∧ (claimOf (landWithP inp json ws o l dir ag it rd on cid extra pr)).committed = true :=
  ⟨by simp [replyTail],
   land_commits_on_success inp json ws o l dir ag it rd on cid extra pr hg⟩

#print axioms appendsOf_append
#print axioms appendsOf_noOut_batch
#print axioms land_commits_on_success
#print axioms land_reply_agrees_on_committed
#print axioms refusal_claims_nothing
end Mochi.Impl.Agent
