import Mochi.Disk.TextOwn

/-!
# C16-R-disk: the owner of a text id by binary search

`ownerOf R x` (`Disk/TextOwn.lean`) is the last row of `R` whose first text id
is at most `x`. With the rows sorted by first text id (checked: `chainB`), that
is the row before the partition point, found by binary search (`ownerOfA_eq`).
The text ids' order is checked as the store is read, one change at a time
(`monoF`, `monoF_pairwise`), so the check never holds the store.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast

/-! ## Checking an order by neighbours -/

def chainB (r : Nat → Nat → Bool) : List Nat → Bool
  | a :: b :: t => r a b && chainB r (b :: t)
  | _ => true

theorem chainB_pairwise (r : Nat → Nat → Bool) (ht : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    ∀ L, chainB r L = true → L.Pairwise (fun a b => r a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [chainB, Bool.and_eq_true] at h
    have ih := chainB_pairwise r ht (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.1 hy with e | e
    · subst e; exact h.1
    · exact ht a b y h.1 ((List.pairwise_cons.1 ih).1 y e)

/-- One step of the streaming check that text ids strictly increase. -/
def monoF (s : Bool × Option Nat) (x : Nat) : Bool × Option Nat :=
  (s.1 && s.2.all (· < x), some x)

theorem monoF_pairwise : ∀ (ids : List Nat) (b : Bool) (p : Option Nat),
    (ids.foldl monoF (b, p)).1 = true →
      b = true ∧ (∀ x ∈ ids, p.all (· < x) = true) ∧ ids.Pairwise (· < ·)
  | [], b, p, h => by simpa using h
  | x :: xs, b, p, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := monoF_pairwise xs _ _ h
    simp only [Bool.and_eq_true] at h1
    refine ⟨h1.1, ?_, List.Pairwise.cons (fun y hy => by simpa using h2 y hy) h3⟩
    intro y hy
    rcases List.mem_cons.1 hy with e | e
    · subst e; exact h1.2
    · have hxy : x < y := by simpa using h2 y e
      cases p with
      | none => rfl
      | some q =>
        have : q < x := by simpa using h1.2
        simp only [Option.all_some, decide_eq_true_eq]; omega

/-! ## The partition point -/

/-- The number of `a`'s first rows whose first component is at most `x` (`a` sorted). -/
def cntLe (a : Array (Nat × ChangeId)) (x : Nat) (lo hi : Nat) : Nat :=
  if lo < hi then
    if (a[(lo + hi) / 2]?.map (·.1)).getD 0 ≤ x then cntLe a x ((lo + hi) / 2 + 1) hi
    else cntLe a x lo ((lo + hi) / 2)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Sorted by first component. -/
def SortedA (a : Array (Nat × ChangeId)) : Prop :=
  ∀ (i j : Nat) (r q : Nat × ChangeId), i ≤ j → a[i]? = some r → a[j]? = some q → r.1 ≤ q.1

theorem cntLe_spec (a : Array (Nat × ChangeId)) (x : Nat) (hs : SortedA a) :
    ∀ lo hi, hi ≤ a.size → lo ≤ hi → (∀ i r, i < lo → a[i]? = some r → r.1 ≤ x) →
      (∀ i r, hi ≤ i → a[i]? = some r → x < r.1) →
      cntLe a x lo hi ≤ a.size ∧ (∀ i r, i < cntLe a x lo hi → a[i]? = some r → r.1 ≤ x) ∧
        (∀ i r, cntLe a x lo hi ≤ i → a[i]? = some r → x < r.1) := by
  intro lo hi h1 h2 hl hh
  unfold cntLe
  split
  · rename_i hlt
    have hm : (lo + hi) / 2 < a.size := by omega
    have hget : a[(lo + hi) / 2]? = some a[(lo + hi) / 2] := by simp [hm]
    rw [hget]
    simp only [Option.map_some, Option.getD_some]
    split
    · rename_i hle
      apply cntLe_spec a x hs _ _ h1 (by omega) _ hh
      intro i r hik hr
      by_cases e : i < lo
      · exact hl i r e hr
      · have := hs i ((lo + hi) / 2) r _ (by omega) hr hget
        omega
    · rename_i hgt
      apply cntLe_spec a x hs _ _ (by omega) (by omega) hl
      intro i r hik hr
      have := hs ((lo + hi) / 2) i _ r hik hget hr
      omega
  · exact ⟨by omega, hl, fun i r hik hr => hh i r (by omega) hr⟩
termination_by lo hi => hi - lo

/-- A filter whose test holds on a prefix and fails after it is that prefix. -/
theorem filter_prefix {α} (p : α → Bool) (L : List α) (k : Nat) (hk : k ≤ L.length)
    (h1 : ∀ i (h : i < L.length), i < k → p L[i] = true)
    (h2 : ∀ i (h : i < L.length), k ≤ i → p L[i] = false) : L.filter p = L.take k := by
  conv => lhs; rw [← List.take_append_drop k L]
  rw [List.filter_append]
  have e1 : (L.take k).filter p = L.take k := by
    rw [List.filter_eq_self]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take] at hi
    rw [List.getElem_take]
    exact h1 i (by omega) (by omega)
  have e2 : (L.drop k).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    simp [h2 (k + i) (by omega) (by omega)]
  rw [e1, e2, List.append_nil]

/-- **The owner by binary search.** -/
def ownerOfA (a : Array (Nat × ChangeId)) (x : Nat) : Option ChangeId :=
  let k := cntLe a x 0 a.size
  if k = 0 then none else a[k - 1]?.map (·.2)

theorem ownerOfA_eq (a : Array (Nat × ChangeId)) (hs : SortedA a) (x : Nat) :
    ownerOfA a x = ownerOf a.toList x := by
  obtain ⟨hk, hlo, hhi⟩ := cntLe_spec a x hs 0 a.size (Nat.le_refl _) (Nat.zero_le _)
    (fun i r h _ => absurd h (Nat.not_lt_zero _)) (fun i r h hr => by
      have : a.size ≤ i := h
      simp [Array.getElem?_eq_none this] at hr)
  have hf : a.toList.filter (fun r => decide (r.1 ≤ x)) = a.toList.take (cntLe a x 0 a.size) := by
    apply filter_prefix _ _ _ (by simpa using hk)
    · intro i h hi
      have := hlo i a.toList[i] hi (by simp)
      simpa using this
    · intro i h hi
      have := hhi i a.toList[i] hi (by simp)
      simp only [decide_eq_false_iff_not, Nat.not_le]; exact this
  unfold ownerOfA ownerOf
  rw [hf]
  simp only
  split
  · rename_i h0; rw [h0]; simp
  · rename_i h0
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_take, Array.length_toList]
    rw [Nat.min_eq_left hk, List.getElem?_take]
    simp only [show cntLe a x 0 a.size - 1 < cntLe a x 0 a.size by omega, ↓reduceIte,
      Array.getElem?_toList]

theorem sortedA_of_chain (a : Array (Nat × ChangeId))
    (h : chainB (fun u v => decide (u ≤ v)) (a.toList.map (·.1)) = true) : SortedA a := by
  have hp := chainB_pairwise _ (fun u v w h1 h2 => by simp at h1 h2 ⊢; omega) _ h
  rw [List.pairwise_iff_getElem] at hp
  intro i j r q hij hr hq
  rcases Nat.eq_or_lt_of_le hij with e | e
  · subst e; rw [hr] at hq; cases hq; exact Nat.le_refl _
  · have hi : i < a.size := by
      rcases Nat.lt_or_ge i a.size with c | c
      · exact c
      · simp [Array.getElem?_eq_none c] at hr
    have hj : j < a.size := by
      rcases Nat.lt_or_ge j a.size with c | c
      · exact c
      · simp [Array.getElem?_eq_none c] at hq
    have := hp i j (by simpa using hi) (by simpa using hj) e
    simp only [List.getElem_map, Array.getElem_toList, decide_eq_true_eq] at this
    rw [Array.getElem?_eq_getElem hi] at hr
    rw [Array.getElem?_eq_getElem hj] at hq
    cases hr; cases hq; exact this

end Mochi.Disk
