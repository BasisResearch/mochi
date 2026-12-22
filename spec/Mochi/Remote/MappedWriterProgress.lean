import Mochi.Remote.MappedWriter
import Mochi.Remote.QueueProgress

namespace Mochi.Remote.MappedWriter
variable {α : Type}

/-- One mutex operation or a tick without a queue change. The label records
arrivals and whether a previously active job left the queue. -/
inductive Tick : Queue α → Queue α → List α → Bool → Prop where
  | idle (q) : Tick q q [] false
  | enqueue {q r x cap start} (h : join cap start q x = some r) : Tick q r [x] false
  | select {q r x} (h : take q = some (x,r)) : Tick q r [] false
  | release (q) : Tick q (finish q) [] q.active.isSome

structure Run (α : Type) where
  state : Nat → Queue α
  arrivals : Nat → List α
  leaves : Nat → Bool
  step : ∀ n, Tick (state n) (state (n+1)) (arrivals n) (leaves n)

variable (u : Run α)

theorem Tick.project {q r : Queue α} {a d} (h : Tick q r a d) :
    pending r = (if d then (pending q).tail else pending q) ++ a := by
  cases h with
  | idle => simp
  | enqueue h => exact join_pending h
  | select h => simpa using (take_pending h).1
  | release => simpa using finish_pending q

def trace : QueueProgress.Trace α where
  pending n := pending (u.state n)
  incoming := u.arrivals
  done := u.leaves
  step n := (u.step n).project

theorem active_of_leave {n : Nat} {x : α}
    (f : QueueProgress.Finishes (trace u) x n) :
    (u.state n).active = some x ∧ u.state (n+1) = finish (u.state n) := by
  suffices ∀ {q r : Queue α} {a d}, Tick q r a d → (pending q).head? = some x →
      d = true → q.active = some x ∧ r = finish q from this (u.step n) f.1 f.2
  intro q r a d h
  cases h with
  | release => cases e : q.active <;> simp [pending,e]
  | _ => simp

/-- A successful join bounds the rank even if HTTP accounting changes.
The external service hypothesis only mentions some release, never x. -/
theorem join_to_release {n cap start B : Nat} {x : α}
    (h : join cap start (u.state n) x = some (u.state (n+1)))
    (service : ∀ i, pending (u.state i) ≠ [] → ∃ k, k < B ∧ u.leaves (i+k) = true) :
    ∃ m, n+1 ≤ m ∧ m < n+1 + cap*B ∧
      (u.state m).active = some x ∧ u.state (m+1) = finish (u.state m) := by
  obtain ⟨m,l,t,f⟩ := QueueProgress.by_rank (trace u) (B := B) service x (n+1)
    (pending (u.state n)) [] (join_pending h)
  have rank : (pending (u.state n)).length + 1 ≤ cap := by
    have lt := (joined h).2.2.2.2.1
    simp [pending,size] at lt ⊢
    omega
  exact ⟨m,l,Nat.lt_of_lt_of_le t (Nat.add_le_add_left (Nat.mul_le_mul_right B rank) _),
    active_of_leave u f⟩

end Mochi.Remote.MappedWriter
