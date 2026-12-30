import Veil.Core.Tools.ModelChecker.TransitionSystem
namespace Mode
inductive Stage where | openBatch | ready | done | refused
structure State where
  stage : Stage
  version : Nat
  base : Nat
  work : Nat
  visible : Nat
inductive Action where | prepare | move | retire | commit | reject
structure Input where
  history : Nat
  edits : Nat
  modes : Nat

def machine : Veil.RelationalTransitionSystem Input State Action where
  assumptions _ := True
  init i s := s = ⟨.openBatch,i.history,i.history,0,0⟩
  tr i s a t := match a with
    | .prepare => s.stage = .openBatch ∧ t = {s with stage := .ready, base := s.version, work := i.edits+i.modes}
    | .move => s.stage = .ready ∧ t = {s with version := s.version+1}
    | .retire => s.stage = .ready ∧ t = {s with stage := .openBatch, work := 0}
    | .commit => s.stage = .ready ∧ s.version = s.base ∧ t = {s with stage := .done, visible := s.work}
    | .reject => s.stage = .ready ∧ t = {s with stage := .refused}

theorem atomic (i : Input) (s : State) (h : machine.reachable i s) :
    s.work ≤ i.edits+i.modes ∧ (s.stage = .ready → s.work = i.edits+i.modes) ∧
    (s.stage = .done → s.visible = i.edits+i.modes ∧ s.version = s.base) ∧
    (s.stage ≠ .done → s.visible = 0) := by
  induction h with
  | init s _ hi =>
    change s = _ at hi
    subst s
    simp
  | step s t _ hn ih =>
    obtain ⟨a, ha⟩ := hn
    cases a <;> simp [machine] at ha ⊢ <;> grind
#print axioms atomic
end Mode
