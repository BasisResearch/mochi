import Mochi.Impl.Fast.Diff

/-!
# Diffing a file against itself gives no ops

`diffLinesF_same`: when the new lines are exactly the old lines' texts,
`diffLinesF` returns no ops, no texts and the same next id. The fast snapshot
(`Fast/SnapshotFast.lean`) uses it to skip the diff of unchanged files.
-/

namespace Mochi.Impl.Fast

open Mochi.Lines

theorem takeWhile_zip_self (a : List Bytes) :
    ((a.zip a).takeWhile (fun (x, y) => x == y)).length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [List.zip_cons_cons, List.takeWhile_cons, ih]

theorem lcsPairs_self (a : List Bytes) : lcsPairs a a = (List.range a.length).map fun k => (k, k) := by
  simp only [lcsPairs, takeWhile_zip_self, List.drop_length, List.reverse_nil, List.zip_nil_left,
    List.takeWhile_nil, List.length_nil, Nat.sub_zero, List.take_nil]
  simp

/-- The diagonal pairs `(k, k)` for `s ≤ k < s + m`. -/
def diag (s m : Nat) : List (Nat × Nat) := (List.range' s m).map fun k => (k, k)

theorem range_diag (n : Nat) : (List.range n).map (fun k => (k, k)) = diag 0 n := by
  simp [diag, List.range_eq_range']

theorem validPairsF_diag (a : Array Bytes) : ∀ s m, s + m ≤ a.size → validPairsF a a (diag s m) = true
  | _, 0, _ => rfl
  | s, m + 1, h => by
    have hs : s < a.size := by omega
    simp only [diag, List.range'_succ, List.map_cons] at *
    simp only [validPairsF, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, validPairsF_diag a (s + 1) m (by omega)⟩
    · simp [Array.getElem?_eq_getElem hs]
    · cases m with
      | zero => simp
      | succ m => simp [List.range'_succ]

theorem keepMapF_some (ids : Array OpId) (n : Nat) (hn : ids.size = n) :
    ∀ s m (km : Array (Option OpId)), s + m ≤ n → km.size = n → (∀ j < s, ∃ x, km[j]? = some (some x)) →
    let km' := (diag s m).foldl (keepStep ids n) km
    km'.size = n ∧ ∀ j < s + m, ∃ x, km'[j]? = some (some x)
  | s, 0, km, _, hk, hj => by simpa [diag] using ⟨hk, hj⟩
  | s, m + 1, km, h, hk, hj => by
    simp only [diag, List.range'_succ, List.map_cons, List.foldl_cons]
    have hs : s < n := by omega
    have step : (keepStep ids n km (s, s)).size = n ∧
        ∀ j < s + 1, ∃ x, (keepStep ids n km (s, s))[j]? = some (some x) := by
      unfold keepStep
      split
      · refine ⟨by simp [hk], fun j hj' => ?_⟩
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        by_cases hsj : s = j
        · subst hsj
          simp only [if_true, hk, hs, Array.getElem?_eq_getElem (show s < ids.size by omega)]
          exact ⟨_, rfl⟩
        · rw [if_neg hsj]; exact hj j (by omega)
      · rename_i hc
        refine ⟨hk, fun j hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hl | rfl
        · exact hj j hl
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
          have hne := hc hs
          rw [getElem!_def, Array.getElem?_eq_getElem (show j < km.size by omega)] at hne
          simp only at hne
          rw [Array.getElem?_eq_getElem (show j < km.size by omega)]
          cases h' : km[j] with
          | none => rw [h'] at hne; exact absurd rfl hne
          | some x => exact ⟨x, rfl⟩
    have := keepMapF_some ids n hn (s + 1) m (keepStep ids n km (s, s)) (by omega) step.1 step.2
    simpa [diag, Nat.add_assoc, Nat.add_comm 1 m] using this

theorem insLoopF_kept (km nk : Array (Option OpId)) : ∀ (ys : List Bytes) (j : Nat) (last : Option OpId)
    (ops : Array (Nat × Raw)) (texts : Array (Nat × Bytes)) (n : Nat),
    (∀ i, j ≤ i → i < j + ys.length → (km[i]!).isSome) →
    insLoopF km nk j ys last ops texts n = (ops, texts, n)
  | [], _, _, _, _, _, _ => rfl
  | y :: ys, j, last, ops, texts, n, h => by
    unfold insLoopF
    have hj := h j (Nat.le_refl _) (by simp)
    cases hk : km[j]! with
    | none => rw [hk] at hj; cases hj
    | some x =>
      simp only
      exact insLoopF_kept km nk ys (j + 1) (some x) ops texts n fun i h1 h2 =>
        h i (by omega) (by simp at h2 ⊢; omega)

theorem keptStep_diag (ids : Array OpId) : ∀ s m (S : Std.HashSet OpId) (x : OpId),
    S.contains x = true ∨ (∃ k, s ≤ k ∧ k < s + m ∧ ids[k]? = some x) →
    ((diag s m).foldl (keptStep ids) S).contains x = true
  | s, 0, S, x, h => by
    rcases h with h | ⟨k, h1, h2, _⟩
    · simpa [diag] using h
    · omega
  | s, m + 1, S, x, h => by
    simp only [diag, List.range'_succ, List.map_cons, List.foldl_cons]
    apply keptStep_diag ids (s + 1) m
    rcases h with h | ⟨k, h1, h2, h3⟩
    · left; unfold keptStep; split <;> simp [h]
    · by_cases hk : k = s
      · subst hk; left; unfold keptStep; rw [h3]; simp
      · right; exact ⟨k, by omega, by omega, h3⟩

theorem delLoopF_kept (kept : Std.HashSet OpId) : ∀ (xs : List OpId) (ops : Array (Nat × Raw)) (n : Nat),
    (∀ x ∈ xs, kept.contains x = true) → delLoopF kept xs ops n = (ops, n)
  | [], _, _, _ => rfl
  | x :: xs, ops, n, h => by
    unfold delLoopF
    rw [if_pos (h x (by simp))]
    exact delLoopF_kept kept xs ops n fun y hy => h y (by simp [hy])

/-- **Diffing a file against itself gives no ops.** -/
theorem diffLinesF_same (old : List (OpId × Bytes)) (new : List Bytes) (next : Nat)
    (h : old.map (·.2) = new) : diffLinesF old new next = (#[], #[], next) := by
  subst h
  unfold diffLinesF
  simp only [lcsPairs_self, range_diag, List.length_map]
  have hv : validPairsF (old.map (·.2)).toArray (old.map (·.2)).toArray (diag 0 old.length) = true :=
    validPairsF_diag _ 0 _ (by simp)
  simp only [hv, if_true]
  have hids : (old.map (·.1)).toArray.size = old.length := by simp
  obtain ⟨-, hall⟩ := keepMapF_some (old.map (·.1)).toArray old.length hids 0 old.length
    (Array.replicate old.length none) (by omega) (by simp) (by intro j hj; omega)
  rw [delLoopF_kept _ _ _ _ ?_]
  · exact insLoopF_kept _ _ _ 0 none #[] #[] next fun i _ hi => by
      obtain ⟨x, hx⟩ := hall i (by simpa using hi)
      unfold keepMapF
      rw [getElem!_def, hx]; rfl
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    apply keptStep_diag _ 0 _ {} _ (Or.inr ⟨k, by omega, by simpa using hk, ?_⟩)
    simp [List.getElem?_eq_getElem (by simpa using hk)]

end Mochi.Impl.Fast
