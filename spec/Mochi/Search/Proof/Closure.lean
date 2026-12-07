import Mochi.Search.Index

/-!
# The reachability walk is transitive closure

`mem_reach`: `j ∈ reach adj a` iff `j` is reachable from `a` by one or more
edges of `adj` (out-of-range targets are not edges). The invariant of
`closure`: everything marked is reachable, and every edge out of a marked
node ends at a marked node or at a node still to visit.
-/

namespace Mochi.Search

/-- An edge of an adjacency array. -/
def Edge (adj : Array (List Nat)) (i j : Nat) : Prop := j ∈ (adj[i]?.getD []) ∧ j < adj.size

/-- Marked. -/
def Vis (vis : Array Bool) (j : Nat) : Prop := vis[j]? = some true

theorem vis_set {vis : Array Bool} {v : Nat} (h : v < vis.size) (j : Nat) :
    Vis (vis.set v true h) j ↔ j = v ∨ Vis vis j := by
  unfold Vis
  rw [Array.getElem?_set]
  by_cases hj : v = j
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

theorem size_closure (adj : Array (List Nat)) (vis : Array Bool) (work : List Nat) :
    (closure adj vis work).size = vis.size := by
  fun_induction closure adj vis work <;> simp_all

theorem closure_spec (adj : Array (List Nat)) (R : Nat → Prop)
    (hR : ∀ j, R j → ∀ k, Edge adj j k → R k) :
    ∀ (vis : Array Bool) (work : List Nat), vis.size = adj.size →
      (∀ j, Vis vis j → R j) → (∀ j ∈ work, j < adj.size → R j) →
      (∀ j, Vis vis j → ∀ k, Edge adj j k → Vis vis k ∨ k ∈ work) →
      (∀ j, Vis (closure adj vis work) j → R j) ∧ (∀ j, Vis vis j → Vis (closure adj vis work) j) ∧
      (∀ j ∈ work, j < adj.size → Vis (closure adj vis work) j) ∧
      (∀ j, Vis (closure adj vis work) j → ∀ k, Edge adj j k → Vis (closure adj vis work) k) := by
  intro vis work
  fun_induction closure adj vis work with
  | case1 vis =>
    intro _ hS _ hC
    refine ⟨hS, fun _ h => h, by simp, fun j hj k hk => ?_⟩
    rcases hC j hj k hk with h | h
    · exact h
    · simp at h
  | case2 vis v w h hv ih =>
    intro hn hS hW hC
    have hvv : Vis vis v := by simp [Vis, h, hv]
    obtain ⟨i1, i2, i3, i4⟩ := ih hn hS (fun j hj => hW j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => by
        rcases hC j hj k hk with h' | h'
        · exact Or.inl h'
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact Or.inl hvv
          · exact Or.inr h')
    refine ⟨i1, i2, fun j hj hjn => ?_, i4⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact i2 _ hvv
    · exact i3 j hj hjn
  | case3 vis v w h hv ih =>
    intro hn hS hW hC
    have hRv : R v := hW v (List.mem_cons_self ..) (hn ▸ h)
    obtain ⟨i1, i2, i3, i4⟩ := ih (by simp [hn])
      (fun j hj => by
        rcases (vis_set h j).1 hj with rfl | hj
        · exact hRv
        · exact hS j hj)
      (fun j hj hjn => by
        rcases List.mem_append.1 hj with hj | hj
        · exact hR v hRv j ⟨hj, hjn⟩
        · exact hW j (List.mem_cons_of_mem _ hj) hjn)
      (fun j hj k hk => by
        rcases (vis_set h j).1 hj with rfl | hj
        · exact Or.inr (List.mem_append_left _ hk.1)
        · rcases hC j hj k hk with h' | h'
          · exact Or.inl ((vis_set h k).2 (Or.inr h'))
          · rcases List.mem_cons.1 h' with rfl | h'
            · exact Or.inl ((vis_set h _).2 (Or.inl rfl))
            · exact Or.inr (List.mem_append_right _ h'))
    refine ⟨i1, fun j hj => i2 j ((vis_set h j).2 (Or.inr hj)), fun j hj hjn => ?_, i4⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact i2 _ ((vis_set h _).2 (Or.inl rfl))
    · exact i3 j (List.mem_append_right _ hj) hjn
  | case4 vis v w h ih =>
    intro hn hS hW hC
    obtain ⟨i1, i2, i3, i4⟩ := ih hn hS (fun j hj => hW j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => by
        rcases hC j hj k hk with h' | h'
        · exact Or.inl h'
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact absurd (hn ▸ hk.2) h
          · exact Or.inr h')
    refine ⟨i1, i2, fun j hj hjn => ?_, i4⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact absurd (hn ▸ hjn) h
    · exact i3 j hj hjn

theorem mem_reach (adj : Array (List Nat)) (a j : Nat) :
    j ∈ reach adj a ↔ Relation.TransGen (Edge adj) a j := by
  let R := Relation.TransGen (Edge adj) a
  have hR : ∀ j, R j → ∀ k, Edge adj j k → R k := fun j hj k hk => Relation.TransGen.tail hj hk
  have hsz : (Array.replicate adj.size false).size = adj.size := by simp
  have hnone : ∀ j, ¬ Vis (Array.replicate adj.size false) j := by
    intro j h; simp [Vis, Array.getElem?_replicate] at h
  obtain ⟨i1, _, i3, i4⟩ := closure_spec adj R hR (Array.replicate adj.size false) (adj[a]?.getD []) hsz
    (fun j h => absurd h (hnone j)) (fun j hj hjn => Relation.TransGen.single ⟨hj, hjn⟩)
    (fun j h => absurd h (hnone j))
  have hsize := size_closure adj (Array.replicate adj.size false) (adj[a]?.getD [])
  rw [hsz] at hsize
  unfold reach
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, hv⟩
    apply i1
    unfold Vis
    revert hv
    cases (closure adj (Array.replicate adj.size false) (adj[a]?.getD []))[j]? <;> simp
  · intro hj
    have hV : Vis (closure adj (Array.replicate adj.size false) (adj[a]?.getD [])) j := by
      induction hj with
      | single h => exact i3 _ h.1 h.2
      | tail _ h ih => exact i4 _ ih _ h
    have hjn : j < adj.size := by
      cases hj with
      | single h => exact h.2
      | tail _ h => exact h.2
    exact ⟨hjn, by unfold Vis at hV; simp [hV]⟩

end Mochi.Search
