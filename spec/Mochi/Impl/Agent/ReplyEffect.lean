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

#print axioms appends_nil_file
#print axioms noEffect_of_replyOnly
#print axioms failA_replyOnly
#print axioms reads_have_no_effect
end Mochi.Impl.Agent
