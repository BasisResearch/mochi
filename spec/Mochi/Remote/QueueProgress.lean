import Mochi.Remote.Limits

/-! Conditional progress for the serial write lane. Each tick ends in either
a terminal disposition of the oldest outstanding job or no disposition.
Outstanding includes the job in service. A refusal counts, a retry does not.
The IO scheduler must separately establish FIFO, accounting and service. -/
namespace Mochi.Remote.QueueProgress

structure Trace (α : Type) where
  pending : Nat → List α
  incoming : Nat → List α
  done : Nat → Bool
  step : ∀ n, pending (n+1) =
    (if done n then (pending n).tail else pending n) ++ incoming n

variable {α : Type} (x : Trace α)

/-- Some work finishes in each nonempty window. No choice of job is assumed. -/
def Service (B : Nat) : Prop :=
  ∀ n, x.pending n ≠ [] → ∃ k, k < B ∧ x.done (n+k) = true

def Finishes (r : α) (n : Nat) : Prop :=
  (x.pending n).head? = some r ∧ x.done n = true

private theorem first {n B : Nat} (p : List α)
    (hp : ∃ s, x.pending n = p ++ s)
    (h : ∃ k, k < B ∧ x.done (n+k) = true) :
    ∃ m, n ≤ m ∧ m < n+B ∧ x.done m = true ∧ ∃ s, x.pending m = p ++ s := by
  obtain ⟨k,hk,hd⟩ := h
  induction k generalizing n B with
  | zero => exact ⟨n, Nat.le_refl n, by omega, hd, hp⟩
  | succ k ih =>
    cases e : x.done n with
    | true => exact ⟨n, Nat.le_refl n, by omega, e, hp⟩
    | false =>
      obtain ⟨s,hs⟩ := hp
      have next : ∃ t, x.pending (n+1) = p ++ t :=
        ⟨s ++ x.incoming n, by rw [x.step, hs]; simp [e]⟩
      obtain ⟨m,lo,hi,d,t⟩ := ih (B := B-1) next (by omega)
        (by rwa [show n+1+k = n+k.succ by omega])
      exact ⟨m, by omega, by omega, d, t⟩

/-- Arrivals may be arbitrary, even when the queue never drains. -/
theorem by_rank {B : Nat} (service : Service x B) (r : α)
    (n : Nat) (ahead rest : List α) (atRank : x.pending n = ahead ++ r :: rest) :
    ∃ m, n ≤ m ∧ m < n + (ahead.length + 1)*B ∧ Finishes x r m := by
  induction ahead generalizing n rest with
  | nil =>
    obtain ⟨m,lo,hi,d,s,h⟩ := first x [r] ⟨rest,atRank⟩ (service n (by simp [atRank]))
    exact ⟨m,lo,by simpa using hi, by simp [Finishes,h,d]⟩
  | cons a as ih =>
    obtain ⟨m,lo,hi,d,s,h⟩ := first x (a :: (as ++ [r]))
      ⟨rest,by simp [atRank]⟩ (service n (by simp [atRank]))
    have next : x.pending (m+1) = as ++ r :: (s ++ x.incoming m) := by
      rw [x.step,h]; simp [d]
    obtain ⟨j,l,u,f⟩ := ih (m+1) _ next
    refine ⟨j,by omega,?_,f⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- With no uniform latency assumption, eventual service still suffices. -/
theorem eventually_finishes
    (live : ∀ n, x.pending n ≠ [] → ∃ k, x.done (n+k) = true)
    (r : α) (n : Nat) (queued : r ∈ x.pending n) :
    ∃ m, n ≤ m ∧ Finishes x r m := by
  obtain ⟨a,s,h⟩ := List.append_of_mem queued
  clear queued
  induction a generalizing n s with
  | nil =>
    obtain ⟨k,d⟩ := live n (by simp [h])
    obtain ⟨m,l,_,f,t,e⟩ := first x (B := k+1) [r] ⟨s,h⟩ ⟨k,by omega,d⟩
    exact ⟨m,l,by simp [Finishes,e,f]⟩
  | cons b bs ih =>
    obtain ⟨k,d⟩ := live n (by simp [h])
    obtain ⟨m,l,_,f,t,e⟩ := first x (B := k+1) (b :: (bs ++ [r]))
      ⟨s,by simp [h]⟩ ⟨k,by omega,d⟩
    have next : x.pending (m+1) = bs ++ r :: (t ++ x.incoming m) := by
      rw [x.step,e]; simp [f]
    obtain ⟨j,u,g⟩ := ih (m+1) _ next
    exact ⟨j,by omega,g⟩

/-- The shell must account for all outstanding jobs in the post-admit load. -/
theorem admitted {L : Limits} {ld ld' : Load} (withinCap : ld.within L)
    (accepted : admit L ld .land = some ld') {B : Nat} (service : Service x B)
    (r : α) (n : Nat) (accounted : (x.pending n).length ≤ ld'.lands)
    (queued : r ∈ x.pending n) :
    ∃ m, n ≤ m ∧ m < n + L.lands*B ∧ Finishes x r m := by
  obtain ⟨a,s,h⟩ := List.append_of_mem queued
  obtain ⟨m,l,u,f⟩ := by_rank x service r n a s h
  have cap := (admit_bounded withinCap accepted).2.2
  simp [h] at accounted
  exact ⟨m,l,Nat.lt_of_lt_of_le u (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) n),f⟩

/-- The queue can stay within a single slot forever without serving it. -/
theorem stalled (r : α) : ∃ y : Trace α, (∀ n, y.pending n = [r]) ∧
    ¬ ∃ m, Finishes y r m := by
  exact ⟨⟨fun _ => [r], fun _ => [], fun _ => false, fun _ => rfl⟩,
    fun _ => rfl, by simp [Finishes]⟩

end Mochi.Remote.QueueProgress
