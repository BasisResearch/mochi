import Mochi.Hot.Past
import Mochi.Hot.Report

/-!
# Dependencies come earlier in store order

`built_storeOrd`: in a store built by `mochi` commands every change's
dependencies are ids of changes before it in the store (each command submits a
change whose dependencies are landed, and landing leaves the store alone).
`storeOrder_deps`: hence the same for the fast store's `storeOrder`, which
discharges the `hord` hypothesis of `reachB_pastOf_of_ord` (`reachB_pastOf`).
-/

/-- Every change's dependencies are ids of changes before it in the store. -/
def Mochi.Repo.StoreOrd {R : Mochi.Registry} (r : Mochi.Repo R) : Prop :=
  ∀ j (hj : j < r.store.length), ∀ d ∈ r.store[j].deps, d ∈ (r.store.take j).map (·.id)

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli BuiltInv BuiltMain

theorem storeOrd_of_store {r r' : Mochi.Repo R} (h : r'.store = r.store) (ho : r.StoreOrd) : r'.StoreOrd := by
  unfold Mochi.Repo.StoreOrd; rw [h]; exact ho

theorem storeOrd_append {r r' : Mochi.Repo R} {c : Change R} (h : r'.store = r.store ++ [c])
    (hc : ∀ d ∈ c.deps, d ∈ r.store.map (·.id)) (ho : r.StoreOrd) : r'.StoreOrd := by
  unfold Mochi.Repo.StoreOrd; rw [h]
  intro j hj d hd
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < r.store.length
  · rw [List.getElem_append_left hjl] at hd
    rw [List.take_append_of_le_length (Nat.le_of_lt hjl)]
    exact ho j hjl d hd
  · have hje : j = r.store.length := by omega
    subst hje
    rw [List.getElem_append_right (Nat.le_refl _)] at hd
    simp only [Nat.sub_self, List.getElem_singleton] at hd
    rw [List.take_left' rfl]
    exact hc d hd

theorem land_store {s s' : EStore} {i : ChangeId} (h : s.land i = some s') :
    s'.repo.store = s.repo.store := by
  obtain ⟨c, -, -, rfl⟩ := land_id h
  rfl

theorem submit_store {s s' : EStore} {c : Change R} (h : s.submit c = some s') :
    s'.repo.store = s.repo.store ++ [c] := by
  unfold EStore.submit at h
  split at h
  · cases h
  · cases h; rfl

theorem frontier_sub (st : Cli.State) : ∀ x ∈ st.frontier, x ∈ st.store.repo.main := by
  intro x hx
  exact (List.mem_filter.1 hx).1

theorem doSnapshot_store {st st' : Cli.State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {acts : List Action} (h : doSnapshot st W on ag it rd = .ok (st', acts)) :
    ∃ c : Change R, (∀ d ∈ c.deps, d ∈ st.store.repo.main) ∧
      st'.store.repo.store = st.store.repo.store ++ [c] := by
  unfold doSnapshot at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact ⟨_, frontier_sub st, by rw [land_store hl, submit_store hs]⟩
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next hi =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          refine ⟨_, ?_, submit_store hs⟩
          intro d hd
          have : d = i := List.mem_singleton.1 hd
          subst this; exact hi
        next => cases h
      next => cases h
    next => cases h

theorem doSnapshotFolded_store {st st' : Cli.State} {W : Workspace} {on : Option ChangeId} {ag it : String}
    {rd : List (List String)} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {acts : List Action} (h : doSnapshotFolded st W on ag it rd ms = .ok (st', acts)) :
    ∃ c : Change R, (∀ d ∈ c.deps, d ∈ st.store.repo.main) ∧
      st'.store.repo.store = st.store.repo.store ++ [c] := by
  unfold doSnapshotFolded at h
  cases on with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte] at h
    split at h
    next =>
      split at h
      next s hs =>
        split at h
        next => cases h
        next _ v hv =>
          cases h
          have hl : EStore.land st.nextChange s = some v := by
            split at hv
            next s2 hs2 => cases hv; exact hs2
            next => cases hv
          exact ⟨_, frontier_sub st, by rw [land_store hl, submit_store hs]⟩
      next => cases h
    next => cases h
  | some i =>
    simp only [bind, Except.bind, pure, Except.pure, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    next hi =>
      split at h
      next =>
        split at h
        next s hs =>
          cases h
          refine ⟨_, ?_, submit_store hs⟩
          intro d hd
          have : d = i := List.mem_singleton.1 hd
          subst this; exact hi
        next => cases h
      next => cases h
    next => cases h

theorem built_storeOrd {cs : Cli.State} (h : Built cs) : cs.store.repo.StoreOrd := by
  induction h with
  | empty => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | @snapshot st st' _ _ _ _ _ _ _ hb _ hs ih =>
    obtain ⟨c, hc, he⟩ := doSnapshotFolded_store hs
    refine storeOrd_append he (fun d hd => ?_) ih
    obtain ⟨c', hc', hid⟩ := (built_inv hb).1.mainIn d (hc d hd)
    exact hid ▸ List.mem_map_of_mem hc'
  | merge _ hl ih => exact storeOrd_of_store (land_store hl) ih
  | @mergeHeads st st' ag it _ hb hm ih =>
    obtain ⟨-, -, s1, -, hs, hl, -, -⟩ := doMergeHeads_eq hm
    have he : st'.store.repo.store = st.store.repo.store ++ [(mhObj st ag it).change] := by
      rw [land_store hl, submit_store hs]
    refine storeOrd_append he (fun d hd => ?_) ih
    obtain ⟨c', hc', hid⟩ := (built_inv hb).1.mainIn d (frontier_sub st d hd)
    exact hid ▸ List.mem_map_of_mem hc'
  | @chmods st st' ag it ops _ hb hm ih =>
    -- a mode change's deps are the frontier, exactly as `merge-heads` (C27-R-modes-land)
    obtain ⟨-, -, s1, -, hs, hl, -, -⟩ := doChmods_eq hm
    have he : st'.store.repo.store = st.store.repo.store ++ [(chObj st ops ag it).change] := by
      rw [land_store hl, submit_store hs]
    refine storeOrd_append he (fun d hd => ?_) ih
    obtain ⟨c', hc', hid⟩ := (built_inv hb).1.mainIn d (frontier_sub st d hd)
    exact hid ▸ List.mem_map_of_mem hc'

/-! ## The fast store -/

theorem storeOf_pos (st : FState) : ∀ l : List ChangeId,
    (∀ i ∈ l, ∃ o, st.changes[i]? = some o ∧ o.id = i) →
    (l.filterMap fun i => st.changes[i]?.map (expandF st)).map (·.id) = l ∧
      ∀ j (hj : j < l.length) (hj' : j < (l.filterMap fun i => st.changes[i]?.map (expandF st)).length),
        (l.filterMap fun i => st.changes[i]?.map (expandF st))[j].deps = depsOf st l[j] := by
  intro l hl
  induction l with
  | nil => exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons i l ih =>
    obtain ⟨o, ho, hid⟩ := hl i (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    rw [List.filterMap_cons, ho]
    simp only [Option.map_some]
    refine ⟨?_, fun j hj hj' => ?_⟩
    · rw [List.map_cons, ih1]; simp [expandF, hid]
    · cases j with
      | zero => simp [expandF, depsOf, ho]
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih2 j (by simp at hj; omega) (by simp at hj'; omega)

theorem storeOrder_deps {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st) :
    ∀ j (hj : j < st.storeOrder.toList.length), ∀ x ∈ depsOf st st.storeOrder.toList[j],
      x ∈ st.storeOrder.toList.take j := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  obtain ⟨cs, -, hb, -, -, hS, -⟩ := storeOf_twin h hl
  have ho := built_storeOrd hb
  have hall : ∀ i ∈ st.storeOrder.toList, ∃ o, st.changes[i]? = some o ∧ o.id = i := by
    intro i hi
    have hc := (I.ordMem i).1 hi
    cases ho : st.changes[i]? with
    | none => simp [Std.HashMap.contains_eq_isSome_getElem?, ho] at hc
    | some o => exact ⟨o, rfl, I.chgId i o ho⟩
  obtain ⟨h1, h2⟩ := storeOf_pos st _ hall
  have hSt : storeOf st = st.storeOrder.toList.filterMap fun i => st.changes[i]?.map (expandF st) := rfl
  rw [← hSt] at h1 h2
  rw [hS] at h1 h2
  intro j hj x hx
  have hlen : st.storeOrder.toList.length = cs.store.repo.store.length := by
    rw [← h1, List.length_map]
  have hj' : j < cs.store.repo.store.length := hlen ▸ hj
  rw [← h2 j hj hj'] at hx
  have := ho j hj' x hx
  rw [← h1, ← List.map_take]
  exact this

theorem reachB_pastOf {d rd : Disk} (h : Twin d rd) {st : FState} (hl : FState.load d.objs d.log = .ok st)
    {a : ChangeId} (ha : a ∈ st.storeOrder.toList) (b : ChangeId) :
    reachB (depPairs (Forge.Thin.storeOfT st)) a b = (pastOf (depsOf st) st.storeOrder.toList a).contains b := by
  obtain ⟨st₁, cs₁, hl₁, -, -, I, -, -⟩ := twin_inv h
  rw [hl] at hl₁; cases hl₁
  exact reachB_pastOf_of_ord I (storeOrder_deps h hl) ha b

end Mochi.Impl.Agent
