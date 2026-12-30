import Veil.Core.Tools.ModelChecker.TransitionSystem

inductive State where | lazyRoot | forcing | ready deriving DecidableEq
inductive Slot where | free | working | orphan
inductive Action where | force | finish | publish | fork | lose | complete
structure Service where
  root : State
  slot : Slot
  gen : Nat

def service : Veil.RelationalTransitionSystem Nat Service Action where
  assumptions _ := True
  init _ s := s = ⟨.lazyRoot,.free,0⟩
  tr bound s a t := match a with
    | .force => s.root = .lazyRoot ∧ t = {s with root := .forcing}
    | .finish => s.root = .forcing ∧ t = {s with root := .ready}
    | .publish => s.gen < bound ∧ s.root = .ready ∧ t = {s with gen := s.gen+1, root := .lazyRoot}
    | .fork => s.slot = .free ∧ s.root = .ready ∧
        t = {s with slot := if s.root = .forcing then .orphan else .working}
    | .lose => s.slot ≠ .free ∧ t = {s with slot := .free}
    | .complete => s.slot = .working ∧ t = {s with slot := .free}

theorem noOrphan (n : Nat) (s : Service) (h : service.reachable n s) :
    s.slot ≠ .orphan ∧ s.gen ≤ n := by
  induction h with
  | init s _ hi =>
    change s = _ at hi
    subst s
    simp
  | step s t _ hn ih =>
    obtain ⟨a, ha⟩ := hn
    cases a <;> simp [service] at ha ⊢ <;> grind

#print axioms noOrphan
