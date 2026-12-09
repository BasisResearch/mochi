import Mochi.Hot.Stale
import Mochi.Forge.Thin
import Mochi.Impl.Fast.Proof.StoreInv
import Mochi.Impl.Fast.Proof.StoreStable

/-!
# C27 E1: the indexes `staleByH` reads, built from a loaded fast state

`ixGet` (lookup by id), `writersIx` (per-path writers) and `storePos` (store
positions) satisfy the hypotheses of `staleByH_eq` for the store
`storeOfT st`, given the store invariant `Inv`.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- Lookup of a change by id, expanded thin. -/
def ixGet (st : FState) (i : ChangeId) : Option (Change R) := st.changes[i]?.map Mochi.Forge.Thin.expandT

/-- One step of `writersIx`: record change `i` as a writer of each path it writes. -/
def writersStep (st : FState) (i : ChangeId) (m : Std.HashMap Path (List ChangeId)) :
    Std.HashMap Path (List ChangeId) :=
  match st.changes[i]? with
    | some o => ((Mochi.Forge.Thin.expandT o).writes.eraseDups).foldl (fun m p => m.insert p (i :: m.getD p [])) m
    | none => m

/-- For each path, the changes in the store that write it. -/
def writersIx (st : FState) : Std.HashMap Path (List ChangeId) :=
  st.storeOrder.foldr (writersStep st) {}

/-- The position of each change in the store order. -/
def storePos (st : FState) : Std.HashMap ChangeId Nat :=
  (st.storeOrder.toList.zipIdx).foldl (fun m (x, i) => m.insert x i) {}

theorem ixGet_iff {st : FState} (I : st.Inv) {i : ChangeId} {c' : Change R} :
    ixGet st i = some c' ↔ c' ∈ Mochi.Forge.Thin.storeOfT st ∧ c'.id = i := by
  unfold ixGet Mochi.Forge.Thin.storeOfT
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨List.mem_filterMap.2 ⟨i, I.mem_storeOrder ho, by simp [ho]⟩, I.chgId i o ho⟩
  · rintro ⟨hm, rfl⟩
    obtain ⟨a, _, ha⟩ := List.mem_filterMap.1 hm
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ha
    have e : (Mochi.Forge.Thin.expandT o : Change R).id = a := I.chgId a o ho
    rw [e, ho]; rfl

theorem writers_inner (i j : ChangeId) (q : Path) : ∀ (L : List Path) (m : Std.HashMap Path (List ChangeId)),
    j ∈ (L.foldl (fun m p => m.insert p (i :: m.getD p [])) m).getD q [] ↔
      j ∈ m.getD q [] ∨ (j = i ∧ q ∈ L)
  | [], m => by simp
  | p :: L, m => by
    rw [List.foldl_cons, writers_inner i j q L, Std.HashMap.getD_insert]
    by_cases hpq : p = q
    · subst hpq; by_cases hj : j = i <;> simp [hj]
    · have : (p == q) = false := by simp [hpq]
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr h2⟩
      · rintro (h | ⟨h1, h2 | h2⟩)
        · exact Or.inl h
        · exact absurd h2.symm hpq
        · exact Or.inr ⟨h1, h2⟩

theorem writers_outer (st : FState) (j : ChangeId) (p : Path) : ∀ L : List ChangeId,
    j ∈ (L.foldr (writersStep st) {}).getD p [] ↔
      ∃ i ∈ L, ∃ o, st.changes[i]? = some o ∧ j = i ∧ p ∈ (Mochi.Forge.Thin.expandT o).writes
  | [] => by simp
  | i :: L => by
    rw [List.foldr_cons]
    have ih := writers_outer st j p L
    generalize L.foldr (writersStep st) {} = M at ih
    unfold writersStep
    split
    · next o ho =>
      rw [writers_inner, ih, List.mem_eraseDups]
      constructor
      · rintro (⟨k, hk, o', ho', rfl, hw⟩ | ⟨rfl, hw⟩)
        · exact ⟨_, List.mem_cons_of_mem _ hk, o', ho', rfl, hw⟩
        · exact ⟨_, List.mem_cons_self, o, ho, rfl, hw⟩
      · rintro ⟨k, hk, o', ho', rfl, hw⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · rw [ho] at ho'; cases ho'; exact Or.inr ⟨rfl, hw⟩
        · exact Or.inl ⟨_, hk, o', ho', rfl, hw⟩
    · next ho =>
      rw [ih]
      constructor
      · rintro ⟨k, hk, o', ho', rfl, hw⟩
        exact ⟨_, List.mem_cons_of_mem _ hk, o', ho', rfl, hw⟩
      · rintro ⟨k, hk, o', ho', rfl, hw⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · rw [ho] at ho'; cases ho'
        · exact ⟨_, hk, o', ho', rfl, hw⟩

theorem writersIx_iff {st : FState} (I : st.Inv) {p : Path} {i : ChangeId} :
    i ∈ (writersIx st).getD p [] ↔
      ∃ c' ∈ Mochi.Forge.Thin.storeOfT st, c'.id = i ∧ p ∈ c'.writes := by
  unfold writersIx Mochi.Forge.Thin.storeOfT
  rw [← Array.foldr_toList, writers_outer]
  constructor
  · rintro ⟨k, hk, o, ho, rfl, hw⟩
    exact ⟨_, List.mem_filterMap.2 ⟨_, hk, by simp [ho]⟩, I.chgId _ o ho, hw⟩
  · rintro ⟨c', hm, rfl, hw⟩
    obtain ⟨a, ha, hs⟩ := List.mem_filterMap.1 hm
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hs
    have : o.id = a := I.chgId a o ho
    exact ⟨a, ha, o, ho, this, hw⟩

theorem pos_foldl_notin (x : ChangeId) : ∀ (P : List (ChangeId × Nat)) (m : Std.HashMap ChangeId Nat),
    x ∉ P.map Prod.fst → (P.foldl (fun m (x, i) => m.insert x i) m).getD x 0 = m.getD x 0
  | [], _, _ => rfl
  | (y, k) :: P, m, h => by
    rw [List.foldl_cons, pos_foldl_notin x P _ (fun h' => h (List.mem_cons_of_mem _ h')),
      Std.HashMap.getD_insert]
    have : (y == x) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; exact h (by simp [e])
    simp [this]

theorem pos_foldl_mem (x i : ChangeId) : ∀ (P : List (ChangeId × Nat)) (m : Std.HashMap ChangeId Nat),
    (P.map Prod.fst).Nodup → (x, i) ∈ P → (P.foldl (fun m (x, i) => m.insert x i) m).getD x 0 = i
  | [], _, _, h => absurd h (by simp)
  | (y, k) :: P, m, hn, h => by
    rw [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e
      rw [pos_foldl_notin x P _ hn.1, Std.HashMap.getD_insert]; simp
    · exact pos_foldl_mem x i P _ hn.2 h

theorem storePos_get {st : FState} (I : st.Inv) (j : Nat) (hj : j < st.storeOrder.toList.length) :
    (storePos st).getD st.storeOrder.toList[j] 0 = j := by
  unfold storePos
  apply pos_foldl_mem
  · rw [List.zipIdx_map_fst]; exact I.ordNodup
  · rw [List.mem_zipIdx_iff_getElem?]; simp

theorem storePos_pairwise {st : FState} (I : st.Inv) :
    (Mochi.Forge.Thin.storeOfT st).Pairwise
      (fun a b => (storePos st).getD a.id 0 < (storePos st).getD b.id 0) := by
  unfold Mochi.Forge.Thin.storeOfT
  rw [List.pairwise_filterMap, List.pairwise_iff_getElem]
  intro a b ha hb hab x hx y hy
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 hy
  have e1 : o.id = _ := I.chgId _ o ho
  have e2 : o'.id = _ := I.chgId _ o' ho'
  simp only [Mochi.Forge.Thin.expandT]
  rw [e1, e2, storePos_get I a ha, storePos_get I b hb]
  exact hab

end Mochi.Impl.Agent
