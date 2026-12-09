import Mochi.Impl.Agent.Reach
import Mochi.Impl.Agent.Engine
import Mochi.Hot.Lin
import Mochi.Forge.Thin

/-!
# The causal past of a change in one backward pass

`pastOf deps L a` walks `L` from the end once, adding the dependencies of `a`
and of every element already reached. When dependencies point to earlier
positions of `L` (and `L` has no duplicates) it is exactly the set of vertices
reachable from `a` in one or more dependency edges (`mem_pastOf`), so it can
replace the per-change `reachB (depPairs S)`.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- The causal past of `a`: one pass over `L` backwards. -/
def pastOf (deps : ChangeId → List ChangeId) (L : List ChangeId) (a : ChangeId) : Std.HashSet ChangeId :=
  L.reverse.foldl (fun s i => if i == a || s.contains i then s.insertMany (deps i) else s) {}

/-! ## Paths -/

section paths
variable {α : Type}

theorem path'_mono {es es' : List (α × α)} (h : ∀ e ∈ es, e ∈ es') {u b : α} (hp : Path' es u b) :
    Path' es' u b := by
  induction hp with
  | edge he => exact .edge (h _ he)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem path'_first {es : List (α × α)} {u b : α} (hp : Path' es u b) :
    ∃ v, (u, v) ∈ es ∧ (v = b ∨ Path' es v b) := by
  induction hp with
  | @edge u b he => exact ⟨b, he, .inl rfl⟩
  | @trans u m b _ h2 ih1 _ =>
    obtain ⟨v, hv, hv'⟩ := ih1
    refine ⟨v, hv, .inr ?_⟩
    rcases hv' with rfl | hv'
    · exact h2
    · exact .trans hv' h2

/-- A path avoiding a vertex `x` that is the source of every edge of `es₂` and
the target of no edge stays in `es₁`. -/
theorem path'_avoid {es₁ es₂ : List (α × α)} {x : α} (h2 : ∀ e ∈ es₂, e.1 = x)
    (hin : ∀ e ∈ es₁ ++ es₂, e.2 ≠ x) {u b : α} (hp : Path' (es₁ ++ es₂) u b) :
    u ≠ x → Path' es₁ u b ∧ b ≠ x := by
  induction hp with
  | @edge u b he =>
    intro hu
    refine ⟨?_, hin _ he⟩
    rcases List.mem_append.1 he with he | he
    · exact .edge he
    · exact absurd (h2 _ he) hu
  | trans _ _ ih1 ih2 =>
    intro hu
    obtain ⟨p1, hm⟩ := ih1 hu
    obtain ⟨p2, hb⟩ := ih2 hm
    exact ⟨.trans p1 p2, hb⟩

end paths

/-! ## The fold -/

/-- The dependency edges of `L`. -/
abbrev edgesOf (deps : ChangeId → List ChangeId) (L : List ChangeId) : List (ChangeId × ChangeId) :=
  L.flatMap fun i => (deps i).map (i, ·)

theorem mem_edgesOf {deps : ChangeId → List ChangeId} {L : List ChangeId} {u v : ChangeId} :
    (u, v) ∈ edgesOf deps L ↔ u ∈ L ∧ v ∈ deps u := by
  simp only [edgesOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, d, hd, rfl, rfl⟩; exact ⟨hi, hd⟩
  · rintro ⟨hu, hv⟩; exact ⟨u, hu, v, hv, rfl, rfl⟩

/-- The general invariant: run from any start set `s`. -/
theorem fold_past {deps : ChangeId → List ChangeId} (a : ChangeId) : ∀ (L : List ChangeId), L.Nodup →
    (∀ j (hj : j < L.length), ∀ d ∈ deps L[j], d ∈ L.take j) →
    ∀ (s : Std.HashSet ChangeId) (b : ChangeId),
      (L.reverse.foldl (fun s i => if i == a || s.contains i then s.insertMany (deps i) else s) s).contains b
        = true ↔
      (s.contains b = true ∨ ∃ u, (u = a ∨ s.contains u = true) ∧ Path' (edgesOf deps L) u b) := by
  intro L
  rw [← List.reverse_reverse L]
  generalize L.reverse = M
  induction M with
  | nil =>
    intro _ _ s b
    simp only [List.reverse_nil, List.foldl_nil]
    constructor
    · exact .inl
    · rintro (h | ⟨u, -, hp⟩)
      · exact h
      · obtain ⟨v, hv, -⟩ := path'_first hp
        simp [edgesOf] at hv
  | cons x M ih =>
    rw [List.reverse_cons]
    generalize M.reverse = L' at ih
    intro hnd hord s b
    have hnd' : L'.Nodup := (List.nodup_append.1 hnd).1
    have hx : x ∉ L' := fun h => (List.nodup_append.1 hnd).2.2 x h x (List.mem_singleton_self _) rfl
    have hord' : ∀ j (hj : j < L'.length), ∀ d ∈ deps L'[j], d ∈ L'.take j := by
      intro j hj d hd
      have := hord j (by simp; omega) d (by rw [List.getElem_append_left hj]; exact hd)
      rwa [List.take_append_of_le_length (Nat.le_of_lt hj)] at this
    -- every dependency of an element of `L' ++ [x]` lies in `L'`
    have hdl : ∀ i ∈ L' ++ [x], ∀ d ∈ deps i, d ∈ L' := by
      intro i hi d hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      have := hord j hj d hd
      have hjl : j ≤ L'.length := by simp at hj; omega
      rw [List.take_append_of_le_length hjl] at this
      exact List.mem_of_mem_take this
    have hE : edgesOf deps (L' ++ [x]) = edgesOf deps L' ++ (deps x).map (x, ·) := by
      simp [edgesOf, List.flatMap_append]
    have h2 : ∀ e ∈ (deps x).map (x, ·), e.1 = x := by
      intro e he; obtain ⟨d, -, rfl⟩ := List.mem_map.1 he; rfl
    have hin : ∀ e ∈ edgesOf deps L' ++ (deps x).map (x, ·), e.2 ≠ x := by
      intro e he hex
      rw [← hE] at he
      obtain ⟨u, v⟩ := e
      obtain ⟨hu, hv⟩ := mem_edgesOf.1 he
      exact hx (hex ▸ hdl u hu v hv)
    have hdx : ∀ d ∈ deps x, d ≠ x := fun d hd hdx => hx (hdx ▸ hdl x (by simp) d hd)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
      ih hnd' hord', hE]
    by_cases hr : (x == a || s.contains x) = true
    · simp only [hr, ↓reduceIte]
      have hr' : x = a ∨ s.contains x = true := by simpa using hr
      simp only [Std.HashSet.contains_insertMany_list, Bool.or_eq_true, List.contains_iff_mem]
      constructor
      · rintro ((h | h) | ⟨u, hu, hp⟩)
        · exact .inl h
        · exact .inr ⟨x, hr', .edge (List.mem_append_right _ (List.mem_map.2 ⟨b, h, rfl⟩))⟩
        · rcases hu with hu | hu | hu
          · exact .inr ⟨u, .inl hu, path'_mono (fun e he => List.mem_append_left _ he) hp⟩
          · exact .inr ⟨u, .inr hu, path'_mono (fun e he => List.mem_append_left _ he) hp⟩
          · exact .inr ⟨x, hr', .trans (.edge (List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)))
              (path'_mono (fun e he => List.mem_append_left _ he) hp)⟩
      · rintro (h | ⟨u, hu, hp⟩)
        · exact .inl (.inl h)
        · by_cases hux : u = x
          · subst hux
            obtain ⟨v, hv, hv'⟩ := path'_first hp
            have hvd : v ∈ deps u := by
              rcases List.mem_append.1 hv with hv | hv
              · exact absurd (mem_edgesOf.1 hv).1 hx
              · obtain ⟨d, hd, he⟩ := List.mem_map.1 hv
                cases he; exact hd
            rcases hv' with rfl | hv'
            · exact .inl (.inr hvd)
            · exact .inr ⟨v, .inr (.inr hvd), (path'_avoid h2 hin hv' (hdx v hvd)).1⟩
          · exact .inr ⟨u, by rcases hu with hu | hu <;> simp [hu], (path'_avoid h2 hin hp hux).1⟩
    · simp only [Bool.eq_false_iff.2 hr, Bool.false_eq_true, ↓reduceIte]
      have hxa : x ≠ a := fun h => hr (by simp [h])
      have hxs : s.contains x = false := by
        cases h : s.contains x
        · rfl
        · exact absurd (by simp [h]) hr
      constructor
      · rintro (h | ⟨u, hu, hp⟩)
        · exact .inl h
        · exact .inr ⟨u, hu, path'_mono (fun e he => List.mem_append_left _ he) hp⟩
      · rintro (h | ⟨u, hu, hp⟩)
        · exact .inl h
        · have hux : u ≠ x := by
            rintro rfl
            rcases hu with hu | hu
            · exact hxa hu
            · rw [hxs] at hu; cases hu
          exact .inr ⟨u, hu, (path'_avoid h2 hin hp hux).1⟩

/-- **`pastOf` is the causal past**: the vertices reachable from `a` in one or
more dependency edges, when dependencies point to earlier positions. -/
theorem mem_pastOf {deps : ChangeId → List ChangeId} {L : List ChangeId} (hnd : L.Nodup)
    (hord : ∀ j (hj : j < L.length), ∀ d ∈ deps L[j], d ∈ L.take j) {a : ChangeId} (_ha : a ∈ L) (b : ChangeId) :
    (pastOf deps L a).contains b = true ↔ Path' (L.flatMap fun i => (deps i).map (i, ·)) a b := by
  unfold pastOf
  rw [fold_past a L hnd hord {} b]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, or_false]
  constructor
  · rintro ⟨u, rfl, hp⟩; exact hp
  · intro hp; exact ⟨a, rfl, hp⟩

/-! ## The fast store -/

theorem depPairs_storeOfT {st : FState} (I : st.Inv) :
    depPairs (Forge.Thin.storeOfT st) =
      st.storeOrder.toList.flatMap fun i => (depsOf st i).map (i, ·) := by
  unfold depPairs Forge.Thin.storeOfT
  have key : ∀ l : List ChangeId, (∀ i ∈ l, ∃ o, st.changes[i]? = some o ∧ o.id = i) →
      (l.filterMap fun c => st.changes[c]?.map (Forge.Thin.expandT)).flatMap
        (fun c => c.deps.map (c.id, ·)) = l.flatMap fun i => (depsOf st i).map (i, ·) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨o, ho, hid⟩ := hl i (List.mem_cons_self ..)
      rw [List.filterMap_cons, ho, List.flatMap_cons]
      simp only [Option.map_some, List.flatMap_cons]
      rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp [Forge.Thin.expandT, depsOf, ho, hid]
  apply key
  intro i hi
  have hc := (I.ordMem i).1 hi
  cases ho : st.changes[i]? with
  | none => simp [Std.HashMap.contains_eq_isSome_getElem?, ho] at hc
  | some o => exact ⟨o, rfl, I.chgId i o ho⟩

/-- `reachB` over the thin store is `pastOf`, **given** that every dependency
of a stored change comes earlier in `storeOrder` (not part of `FState.Inv`). -/
theorem reachB_pastOf_of_ord {st : FState} (I : st.Inv)
    (hord : ∀ j (hj : j < st.storeOrder.toList.length), ∀ d ∈ depsOf st st.storeOrder.toList[j],
      d ∈ st.storeOrder.toList.take j)
    {a : ChangeId} (ha : a ∈ st.storeOrder.toList) (b : ChangeId) :
    reachB (depPairs (Forge.Thin.storeOfT st)) a b =
      (pastOf (depsOf st) st.storeOrder.toList a).contains b := by
  apply Bool.eq_iff_iff.2
  rw [reachB_iff, depPairs_storeOfT I, mem_pastOf I.ordNodup hord ha]

end Mochi.Impl.Agent
