import Mochi.Remote.ReplanDeadline

/-! Recheck for a prepared loaded hot refresh. The first stale plan can be
discarded and sent back to the planning pool exactly once. Both attempts,
including time between them, share the admission deadline. -/
namespace Mochi.Remote.HotRefresh

inductive Action where
  | accept
  | retry
  | expired
  | stale
  deriving DecidableEq

def remaining (limit admitted now : Nat) : Nat :=
  limit - (now - admitted)

def route (retried fresh : Bool) (limit admitted now : Nat) : Action :=
  if remaining limit admitted now = 0 then .expired
  else if fresh then .accept
  else if retried then .stale
  else .retry

theorem accept_pinned {again fresh limit t now}
    (h : route again fresh limit t now = .accept) :
    fresh = true ∧ now - t < limit := by
  unfold route at h
  split at h
  · contradiction
  · next ht =>
    cases fresh
    · cases again <;> contradiction
    · exact ⟨rfl, by unfold remaining at ht; omega⟩

theorem retry_once {again fresh limit t now}
    (h : route again fresh limit t now = .retry) :
    again = false ∧ fresh = false ∧ 0 < remaining limit t now := by
  unfold route at h
  split at h
  · contradiction
  · next ht =>
    cases fresh
    · cases again
      · exact ⟨rfl,rfl,Nat.pos_of_ne_zero ht⟩
      · contradiction
    · contradiction

theorem retry_budget {limit t now later use}
    (h : route false false limit t now = .retry) (mono : now ≤ later)
    (hu : 0 < use) (hb : use ≤ remaining limit t later) :
    (later - t) + use ≤ limit ∧ ∀ fresh, route true fresh limit t later ≠ .retry := by
  have hh := retry_once h
  unfold remaining at hh hb
  constructor
  · omega
  · intro fresh e
    exact Bool.noConfusion (retry_once e).1

theorem moved_again (limit t now) :
    route true false limit t now = .expired ∨ route true false limit t now = .stale := by
  unfold route
  split <;> simp

#print axioms accept_pinned
#print axioms retry_once
#print axioms retry_budget
#print axioms moved_again
end Mochi.Remote.HotRefresh
