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

#print axioms appends_nil_file
#print axioms noEffect_of_replyOnly
#print axioms failA_replyOnly
end Mochi.Impl.Agent
