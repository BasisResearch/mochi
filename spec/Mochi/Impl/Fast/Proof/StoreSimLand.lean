import Mochi.Impl.Fast.Proof.StoreSimSubmit

/-!
# Landing simulates the reference landing

`landMap` builds, at every key, the change's own ops applied to the merge of
its dependencies' snapshots (`landMap_get`), which is the reference
`landSnap`; the head gets the own ops applied (directly, or through the
`headIs` shortcut), which is the reference merge into the head by
`EStore.landC_head`.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

namespace FState

theorem land_facts {st st' : FState} {i : ChangeId} (h : st.land i = some st') :
    ∃ o, st.changes[i]? = some o ∧ st.mainSet.contains i = false ∧
      (∀ d ∈ o.deps, st.mainSet.contains d = true) ∧
      st' = { st with
        main := st.main.push i
        mainSet := st.mainSet.insert i
        snaps := st.snaps.insert i (st.landMap i o.deps)
        head := (st.landHead i o.deps (st.landMap i o.deps)).1
        headIs := (st.landHead i o.deps (st.landMap i o.deps)).2 } := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => simp [ho] at h
  | some o =>
    refine ⟨o, rfl, ?_⟩
    cases h1 : st.mainSet.contains i <;> cases h2 : o.deps.all st.mainSet.contains <;>
      simp only [ho, h1, h2, bind, Option.bind, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at h
    · cases h
    · cases h
      exact ⟨rfl, fun d hd => List.all_eq_true.1 h2 d hd, rfl⟩
    · cases h
    · cases h

theorem land_none {st : FState} {i : ChangeId} (h : st.land i = none) :
    st.changes[i]? = none ∨ ∃ o, st.changes[i]? = some o ∧
      (st.mainSet.contains i = true ∨ ∃ d ∈ o.deps, st.mainSet.contains d = false) := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => exact .inl rfl
  | some o =>
    refine .inr ⟨o, rfl, ?_⟩
    cases h1 : st.mainSet.contains i <;> cases h2 : o.deps.all st.mainSet.contains <;>
      simp only [ho, h1, h2, bind, Option.bind, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at h
    · right
      obtain ⟨d, hd, hd'⟩ := List.all_eq_false.1 h2
      exact ⟨d, hd, by simpa using hd'⟩
    · cases h
    · exact .inl rfl
    · exact .inl rfl

theorem getD_foldl_insert (f : Path → FRC) (p : Path) : ∀ (L : List Path) (m : PMapF),
    (L.foldl (fun m q => m.insert q (f q)) m).get p = if p ∈ L then f p else m.get p
  | [], m => by simp
  | q :: L, m => by
    rw [List.foldl_cons, getD_foldl_insert f p L]
    by_cases hp : p ∈ L
    · simp [hp]
    · simp only [hp, if_false, List.mem_cons]
      unfold PMapF.get
      rw [Std.HashMap.getD_insert]
      by_cases hq : q = p
      · subst hq; simp
      · simp [hq, Ne.symm hq]

theorem rc_apply_nil (st : FState) (p : Path) (X : FRC) : RC.apply p [] (st.absRC p X) = st.absRC p X := by
  cases p <;> rfl

theorem pmap_get_none {m : PMapF} {p : Path} (h : p ∉ m.toList.map (·.1)) : m.get p = FRC.empty p := by
  unfold PMapF.get
  apply Std.HashMap.getD_eq_fallback
  intro hm
  apply h
  rw [Std.HashMap.map_fst_toList_eq_keys]
  exact Std.HashMap.mem_keys.2 hm

theorem ref_merge_empty {s : EStore} {p : Path} : ∀ ds : List ChangeId,
    (∀ d ∈ ds, s.snapAt d p = RC.empty p) → s.mergeSnaps p ds = RC.empty p
  | [], _ => rfl
  | d :: ds, h => by
    show RC.join p (s.snapAt d p) (s.mergeSnaps p ds) = RC.empty p
    rw [h d (.head _), ref_merge_empty ds fun d' hd' => h d' (.tail _ hd')]
    cases p <;> rfl

variable {st : FState} (I : st.Inv)
include I

theorem Inv.mem_writesOf {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o) (p : Path) :
    p ∈ st.writesOf i ↔ p ∈ (st.expandChange o).writes := by
  have hw : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  rw [hw]
  unfold writesOf
  rw [List.mem_append]
  have hlk := I.lineKeys i o hc p
  cases p with
  | nil =>
    have : ([] : Path) ∉ (st.lineOps.getD i []).map (·.1) := fun h => ((hlk.1 h).1 rfl)
    have ht := I.treeOps i o hc
    constructor
    · rintro (h | h)
      · split at h
        · exact absurd h List.not_mem_nil
        · next hne =>
          have hl : (atKey o.edits []).length ≠ 0 := by
            intro h0
            apply hne
            rw [Array.isEmpty_iff_size_eq_zero, ← Array.length_toList, ht, treeExp_length, h0]
          obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hl)
          exact List.mem_map.2 ⟨e, (atKey_sub he).1, (atKey_sub he).2⟩
      · exact absurd h this
    · intro h
      left
      obtain ⟨e, he, hek⟩ := List.mem_map.1 h
      split
      · next hem =>
        exfalso
        have h0 : (atKey o.edits []).length = 0 := by
          rw [← treeExp_length (st.base i []), ← ht, Array.length_toList]
          exact Array.isEmpty_iff_size_eq_zero.1 hem
        have : e ∈ atKey o.edits [] := by simp [atKey, he, hek]
        exact absurd (List.length_pos_of_mem this) (by omega)
      · exact List.mem_singleton_self _
  | cons k ks =>
    rw [hlk]
    simp

theorem Inv.idsAt_nil_of {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o) {p : Path}
    (hp : p ∉ st.writesOf i) : st.idsAt i p = [] := by
  rw [I.mem_writesOf hc] at hp
  have hw : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
  rw [hw] at hp
  have hnil : atKey o.edits p = [] :=
    atKey_nil_of fun e he hk => hp (List.mem_map.2 ⟨e, he, hk⟩)
  cases p with
  | nil => rw [idsAt_nil, I.treeOps i o hc, hnil]; rfl
  | cons k ks => rw [idsAt_cons, I.lineIds i o hc, hnil]; rfl

/-- `applyOwn`, at any key. -/
theorem Inv.applyOwn_any {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o) (p : Path) {X : FRC}
    (hX : st.FOK p X) :
    st.absRC p (st.applyOwn i p X) = RC.apply p ((st.expandChange o).opsAt p) (st.absRC p X) ∧
    st.FOK p (st.applyOwn i p X) ∧
    ∀ x, x ∈ frcIds p (st.applyOwn i p X) ↔ x ∈ frcIds p X ∨ x ∈ st.idsAt i p := by
  cases p with
  | nil => exact I.applyOwn_tree hc hX
  | cons k ks => exact I.applyOwn_lines hc k ks hX

/-- The snapshot map of a landing, key by key. -/
theorem Inv.landMap_get {s : EStore} (hr : st.SRel s) {i : ChangeId} {o : CObj}
    (hc : st.changes[i]? = some o) (p : Path) :
    st.absRC p ((st.landMap i o.deps).get p) =
      RC.apply p ((st.expandChange o).opsAt p) (s.mergeSnaps p o.deps) ∧
    st.FOK p ((st.landMap i o.deps).get p) ∧
    ∀ x, x ∈ frcIds p ((st.landMap i o.deps).get p) ↔
      (∃ d ∈ o.deps, x ∈ frcIds p (st.snapAt d p)) ∨ x ∈ st.idsAt i p := by
  have hopsNil : p ∉ st.writesOf i → ((st.expandChange o).opsAt p) = [] := fun hp =>
    EStore.opsAt_nil fun h => hp ((I.mem_writesOf hc p).2 h)
  obtain ⟨m1, m2, m3⟩ := I.mergeSnaps hr p o.deps
  by_cases hsing : ∃ d, o.deps = [d]
  · obtain ⟨d, hd⟩ := hsing
    rw [hd] at m1 m2 m3 ⊢
    have hms : st.mergeSnaps p [d] = st.snapAt d p := rfl
    rw [hms] at m1 m2 m3
    have hm : (st.landMap i [d]).get p =
        if p ∈ st.writesOf i then st.applyOwn i p (st.snapAt d p) else st.snapAt d p := by
      show ((st.writesOf i).foldl (fun m q => m.insert q (st.applyOwn i q (st.snapAt d q)))
        (st.snaps.getD d {})).get p = _
      rw [getD_foldl_insert]; rfl
    rw [hm]
    split
    · obtain ⟨a1, a2, a3⟩ := I.applyOwn_any hc p m2
      exact ⟨by rw [a1, m1], a2, fun x => by rw [a3, m3]⟩
    · next hp =>
      rw [hopsNil hp, I.idsAt_nil_of hc hp]
      refine ⟨by rw [← m1, rc_apply_nil], I.snap_fok d p, fun x => by rw [m3]; simp⟩
  · have hK : st.landMap i o.deps = ((o.deps.flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++
        st.writesOf i).eraseDups.foldl (fun m q => m.insert q (st.applyOwn i q (st.mergeSnaps q o.deps)))
        {}) := by
      revert hsing
      cases o.deps with
      | nil => intro _; rfl
      | cons d ds =>
        cases ds with
        | nil => intro h; exact absurd ⟨d, rfl⟩ h
        | cons _ _ => intro _; rfl
    rw [hK, getD_foldl_insert]
    split
    · obtain ⟨a1, a2, a3⟩ := I.applyOwn_any hc p m2
      exact ⟨by rw [a1, m1], a2, fun x => by rw [a3, m3]⟩
    · next hp =>
      rw [show ((∅ : PMapF).get p) = FRC.empty p by simp [PMapF.get]]
      rw [List.mem_eraseDups, List.mem_append, not_or, List.mem_flatMap, not_exists] at hp
      have hw : p ∉ st.writesOf i := hp.2
      have hsd : ∀ d ∈ o.deps, st.snapAt d p = FRC.empty p := fun d hd =>
        pmap_get_none fun h => hp.1 d ⟨hd, h⟩
      rw [hopsNil hw, I.idsAt_nil_of hc hw, ref_merge_empty o.deps fun d hd => by
        rw [hr.snap, hsd d hd, absRC_empty']]
      refine ⟨by rw [absRC_empty']; cases p <;> rfl, fok_empty st p, fun x => ?_⟩
      simp only [List.not_mem_nil, or_false]
      constructor
      · intro h
        exfalso
        cases p <;> simp [frcIds, FRC.empty, FRC.treeOps, FRC.asLines, FL.empty, FL.ops] at h
      · rintro ⟨d, hd, h⟩
        rw [hsd d hd] at h
        exfalso
        cases p <;> simp [frcIds, FRC.empty, FRC.treeOps, FRC.asLines, FL.empty, FL.ops] at h

theorem Inv.absRC_noIds {p : Path} {X : FRC} (h : ∀ x, x ∉ frcIds p X) : st.absRC p X = RC.empty p := by
  cases p with
  | nil =>
    have : X.treeOps.toList = [] := by
      cases hx : X.treeOps.toList with
      | nil => rfl
      | cons y ys => exact absurd (by simp [frcIds, hx]) (h y.id)
    show RC.tree ⟨X.treeOps.toList⟩ = RC.tree ⟨[]⟩
    rw [this]
  | cons k ks =>
    have : X.asLines.ops = [] := by
      cases hx : X.asLines.ops with
      | nil => rfl
      | cons y ys => exact absurd (by simp [frcIds, hx]) (h y)
    show RC.lines (LSnap.apply (X.asLines.ops.filterMap _) LSnap.empty) = RC.lines LSnap.empty
    rw [this]; rfl

omit I in
theorem headApply_get (st : FState) (i : ChangeId) (p : Path) :
    (st.headApply i).get p = if p ∈ st.writesOf i then st.applyOwn i p (st.head.get p) else st.head.get p := by
  unfold headApply; rw [getD_foldl_insert]

omit I in
theorem landHead_cases (st : FState) (i : ChangeId) (deps : List ChangeId) (m : PMapF) :
    (st.landHead i deps m = (m, some i) ∧
      ((∃ d, deps = [d] ∧ st.headIs = some d) ∨ (deps = [] ∧ st.main.isEmpty = true))) ∨
    st.landHead i deps m = (st.headApply i, none) := by
  unfold landHead
  split
  · next d h =>
    split
    · next hdh =>
      refine .inl ⟨rfl, .inl ⟨_, rfl, ?_⟩⟩
      simp at hdh; subst hdh; assumption
    · exact .inr rfl
  · split
    · next hm => exact .inl ⟨rfl, .inr ⟨rfl, hm⟩⟩
    · exact .inr rfl
  · exact .inr rfl

/-- The head after a landing, key by key. -/
theorem Inv.landHead_get {s : EStore} (hr : st.SRel s) {i : ChangeId} {o : CObj}
    (hc : st.changes[i]? = some o) (p : Path) :
    st.absRC p ((st.landHead i o.deps (st.landMap i o.deps)).1.get p) =
      RC.apply p ((st.expandChange o).opsAt p) (st.absRC p (st.head.get p)) ∧
    st.FOK p ((st.landHead i o.deps (st.landMap i o.deps)).1.get p) ∧
    (∀ x, x ∈ frcIds p ((st.landHead i o.deps (st.landMap i o.deps)).1.get p) ↔
      x ∈ frcIds p (st.head.get p) ∨ x ∈ st.idsAt i p) := by
  have hopsNil : p ∉ st.writesOf i → ((st.expandChange o).opsAt p) = [] := fun hp =>
    EStore.opsAt_nil fun h => hp ((I.mem_writesOf hc p).2 h)
  have viaApply : st.absRC p ((st.headApply i).get p) =
      RC.apply p ((st.expandChange o).opsAt p) (st.absRC p (st.head.get p)) ∧
      st.FOK p ((st.headApply i).get p) ∧
      (∀ x, x ∈ frcIds p ((st.headApply i).get p) ↔ x ∈ frcIds p (st.head.get p) ∨ x ∈ st.idsAt i p) := by
    rw [headApply_get]
    split
    · exact I.applyOwn_any hc p (I.head_fok p)
    · next hp =>
      rw [hopsNil hp, I.idsAt_nil_of hc hp, rc_apply_nil]
      exact ⟨rfl, I.head_fok p, fun x => by simp⟩
  obtain ⟨l1, l2, l3⟩ := I.landMap_get hr hc p
  rcases landHead_cases st i o.deps (st.landMap i o.deps) with ⟨heq, ⟨d, hd, hh'⟩ | ⟨hd, hm⟩⟩ | heq
  · rw [heq]
    obtain ⟨_, hhead⟩ := I.headIs d hh'
    have hms : s.mergeSnaps p o.deps = st.absRC p (st.snapAt d p) := by
      rw [hd]
      show RC.join p (s.snapAt d p) (RC.empty p) = _
      rw [hr.snap, rc_join_empty]
    refine ⟨by dsimp only; rw [l1, hms, hhead p], l2, fun x => by dsimp only; rw [l3, hhead p, hd]; simp⟩
  · rw [heq]
    have hmain : st.main.toList = [] := by simpa [Array.isEmpty_iff, Array.toList_eq_nil_iff] using hm
    have hno : ∀ x, x ∉ frcIds p (st.head.get p) := fun x hx => by
      obtain ⟨c, hc, _⟩ := (I.headIds p x).1 hx
      rw [hmain] at hc; cases hc
    refine ⟨by dsimp only; rw [l1, I.absRC_noIds hno, hd]; rfl, l2, fun x => by
      dsimp only; rw [l3, hd]; simp [hno x]⟩
  · rw [heq]; exact viaApply

theorem Inv.landHead_is {i : ChangeId} {o : CObj} {h : ChangeId}
    (hh : (st.landHead i o.deps (st.landMap i o.deps)).2 = some h) :
    h = i ∧ (st.landHead i o.deps (st.landMap i o.deps)).1 = st.landMap i o.deps := by
  revert hh
  unfold landHead
  split
  · split
    · intro hh; cases hh; exact ⟨rfl, rfl⟩
    · intro hh; cases hh
  · split
    · intro hh; cases hh; exact ⟨rfl, rfl⟩
    · intro hh; cases hh
  · intro hh; cases hh

theorem Inv.treeIds_uniq {c c' : ChangeId} (hc : st.changes.contains c = true)
    (hc' : st.changes.contains c' = true) {x : Nat} (hx : x ∈ st.idsAt c []) (hx' : x ∈ st.idsAt c' []) :
    c = c' := by
  obtain ⟨o, ho⟩ := get_of_contains hc
  obtain ⟨o', ho'⟩ := get_of_contains hc'
  rw [idsAt_nil, I.treeOps c o ho, treeExp_ids] at hx
  rw [idsAt_nil, I.treeOps c' o' ho', treeExp_ids] at hx'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', he', hid⟩ := List.mem_map.1 hx'
  exact (I.uniq ho ho' (atKey_sub he).1 (atKey_sub he').1 hid.symm).1

/-- A not landed change's ops are new to the head. -/
theorem Inv.fresh {s : EStore} (hr : st.SRel s) {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o)
    (hnot : i ∉ st.main.toList) (p : Path) : RC.Fresh p ((st.expandChange o).opsAt p) (s.head.get p) := by
  rw [hr.head]
  cases p with
  | nil =>
    rw [← I.treeOps_eq hc]
    have hids : ((st.treeOps.getD i #[]).toList.map (·.id)).Nodup := by
      rw [I.treeOps i o hc, treeExp_ids]; exact atKey_nodup (I.edits_nodup hc) _
    refine ⟨SnapList.nodup_of_map hids, fun x hx hm => ?_⟩
    have hm' : x.id ∈ frcIds [] (st.head.get []) := List.mem_map_of_mem hm
    obtain ⟨c, hcm, hxc⟩ := (I.headIds [] x.id).1 hm'
    have := I.treeIds_uniq (I.mainReg c hcm) (I.contains_of hc) hxc (List.mem_map_of_mem hx)
    subst this; exact hnot hcm
  | cons k ks =>
    show (((st.expandChange o).opsAt (k :: ks) : List Lines.Op)).Nodup ∧
      ∀ x ∈ ((st.expandChange o).opsAt (k :: ks) : List Lines.Op), x ∉ _
    rw [expandChange_lines]
    have hids : ((lineExp (st.base o.id (k :: ks)) (atKey o.edits (k :: ks))).map (·.id)).Nodup := by
      rw [lineExp_ids]; exact atKey_nodup (I.edits_nodup hc) _
    refine ⟨SnapList.nodup_of_map hids, fun x hx hm => ?_⟩
    have hxi : x.id ∈ st.lineIds i (k :: ks) := by
      rw [I.lineIds i o hc, ← lineExp_ids (st.base o.id (k :: ks))]
      exact List.mem_map_of_mem hx
    change x ∈ (LSnap.apply ((st.head.get (k :: ks)).asLines.ops.filterMap _) LSnap.empty).ops at hm
    rcases LSnap.mem_apply_ops.1 hm with hm | hm
    · exact absurd hm List.not_mem_nil
    · obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 hm
      obtain ⟨co, hco, rfl⟩ := Option.map_eq_some_iff.1 hyx
      have hid : (st.exLine (k :: ks) co).id = y := I.envWF y co hco
      rw [hid] at hxi
      obtain ⟨c, hcm, hyc⟩ := (I.headIds (k :: ks) y).1 hy
      obtain ⟨oc, hoc⟩ := get_of_contains (I.mainReg c hcm)
      have := I.lineIds_uniq hoc hc hyc hxi
      subst this; exact hnot hcm

end FState

/-- Finding a change in a list of changes with distinct ids. -/
theorem find_of_mem : ∀ {L : List (Change R)} {x : Change R}, (L.map (·.id)).Nodup → x ∈ L →
    L.find? (·.id == x.id) = some x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | y :: L, x, hn, hx => by
    rw [List.find?_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · have hne : y.id ≠ x.id := fun h => (List.nodup_cons.1 hn).1 (List.mem_map.2 ⟨x, hx, h.symm⟩)
      have : (y.id == x.id) = false := by simpa using hne
      rw [this]
      exact find_of_mem (List.nodup_cons.1 hn).2 hx

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.store_ids {s : EStore} (hr : st.SRel s) : s.repo.store.map (·.id) = st.storeOrder.toList := by
  rw [hr.store]
  have : ∀ L : List ChangeId, (∀ c ∈ L, st.changes.contains c = true) →
      (L.filterMap fun c => st.changes[c]?.map st.expandChange).map (·.id) = L := by
    intro L hL
    induction L with
    | nil => rfl
    | cons c L ih =>
      obtain ⟨oc, hoc⟩ := get_of_contains (hL c (.head _))
      rw [List.filterMap_cons, hoc]
      simp only [Option.map_some, List.map_cons]
      rw [ih fun c' h' => hL c' (.tail _ h')]
      congr 1
      exact I.chgId c oc hoc
  exact this _ fun c hc => (I.ordMem c).1 hc

theorem Inv.find_some {s : EStore} (hr : st.SRel s) {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o) :
    s.find i = some (st.expandChange o) := by
  unfold EStore.find
  have hid : (st.expandChange o).id = i := I.chgId i o hc
  have hm : st.expandChange o ∈ s.repo.store := by
    rw [hr.store]
    exact List.mem_filterMap.2 ⟨i, I.mem_storeOrder hc, by rw [hc]; rfl⟩
  have hn : (s.repo.store.map (·.id)).Nodup := by rw [I.store_ids hr]; exact I.ordNodup
  have := find_of_mem hn hm
  rw [hid] at this; exact this

theorem Inv.find_none {s : EStore} (hr : st.SRel s) {i : ChangeId} (hc : st.changes[i]? = none) :
    s.find i = none := by
  unfold EStore.find
  apply List.find?_eq_none.2
  intro x hx hxi
  have : i ∈ st.storeOrder.toList := by
    rw [← I.store_ids hr]; exact List.mem_map.2 ⟨x, hx, by simpa using hxi⟩
  obtain ⟨o, ho⟩ := get_of_contains ((I.ordMem i).1 this)
  rw [hc] at ho; cases ho

end FState

theorem newSnap_eq_landSnap (s : EStore) (c : Change R) (p : Path) :
    (s.newSnap c).get p = s.landSnap c p := by
  rw [EStore.newSnap_get]
  split
  · rfl
  · next hp =>
    have hw : p ∉ c.writes := fun h => hp (EStore.mem_keys.2 (.inr h))
    unfold EStore.landSnap
    rw [EStore.opsAt_nil hw, FState.ref_merge_empty c.deps fun d hd =>
      EStore.get_of_not_mem fun h => hp (EStore.mem_keys.2 (.inl ⟨d, hd, h⟩))]
    cases p <;> rfl

namespace FState

theorem snapAt_insert (st : FState) (i j : ChangeId) (m : PMapF) (p : Path) :
    ((st.snaps.insert i m).getD j {}).get p = if i = j then m.get p else st.snapAt j p := by
  rw [Std.HashMap.getD_insert]
  by_cases h : i = j
  · simp [h]
  · simp [h, snapAt]

open FState in
theorem sim_land_core {st st' : FState} {s : EStore} {i : ChangeId} (I : st.Inv) (hr : st.SRel s)
    (hrun : EStore.Run EStore.init s) (h : st.land i = some st') :
    st'.Inv ∧ ∃ s', s.land i = some s' ∧ st'.SRel s' := by
  obtain ⟨o, hc, hni, hdeps, rfl⟩ := land_facts h
  clear h
  have hni' : i ∉ st.main.toList := fun h => by rw [(I.mainSet i).2 h] at hni; cases hni
  have hdm : ∀ d ∈ o.deps, d ∈ st.main.toList := fun d hd => (I.mainSet d).1 (hdeps d hd)
  have hmain' : (st.main.push i).toList = st.main.toList ++ [i] := Array.toList_push
  have hmemM : ∀ c, c ∈ (st.main.push i).toList ↔ c ∈ st.main.toList ∨ c = i := by
    intro c; rw [hmain']; simp
  have hcid : (st.expandChange o).id = i := I.chgId i o hc
  have hcdeps : (st.expandChange o).deps = o.deps := rfl
  refine ⟨?_, s.landC (st.expandChange o), ?_, ?_⟩
  · refine {
      ordNodup := I.ordNodup, ordMem := I.ordMem, chgId := I.chgId, treeIds := I.treeIds,
      lineIds := I.lineIds, treeOps := I.treeOps, lineKeys := I.lineKeys, ancReg := I.ancReg,
      ancNone := I.ancNone, ancIrr := I.ancIrr, ancEq := I.ancEq, envWF := I.envWF, opsReg := I.opsReg,
      opsChg := I.opsChg, idsNodup := I.idsNodup, nextId := I.nextId, nextChange := I.nextChange,
      mainNodup := ?_, mainSet := ?_, mainReg := ?_, mainDeps := ?_, mainAnc := ?_, cover := ?_,
      snapKeys := ?_, headIds := ?_, snapIds := ?_, headTree := ?_, snapTree := ?_,
      headOK := ?_, snapOK := ?_, headIs := ?_ }
    · show (st.main.push i).toList.Nodup
      rw [hmain']
      exact List.nodup_append.2 ⟨I.mainNodup, by simp, fun a ha b hb => by
        simp at hb; subst hb; exact fun e => hni' (e ▸ ha)⟩
    · intro c
      show (st.mainSet.insert i).contains c = true ↔ c ∈ (st.main.push i).toList
      rw [Std.HashSet.contains_insert, hmemM, Bool.or_eq_true, beq_iff_eq, I.mainSet]
      exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl, fun h => h.elim .inr (fun h => .inl h.symm)⟩
    · intro c hc'
      rcases (hmemM c).1 hc' with hc' | rfl
      · exact I.mainReg c hc'
      · exact I.contains_of hc
    · intro c hc' oc hoc d hd
      show d ∈ (st.main.push i).toList
      rw [hmemM]
      rcases (hmemM c).1 hc' with hc' | rfl
      · exact .inl (I.mainDeps c hc' oc hoc d hd)
      · rw [hc] at hoc; cases hoc; exact .inl (hdm d hd)
    · intro c hc' a ha
      show a ∈ (st.main.push i).toList
      rw [hmemM]
      rcases (hmemM c).1 hc' with hc' | rfl
      · exact .inl (I.mainAnc c hc' a ha)
      · obtain ⟨d, hd, rfl | ha⟩ := (I.ancEq c o hc a).1 ha
        · exact .inl (hdm a hd)
        · exact .inl (I.mainAnc d (hdm d hd) a ha)
    · -- the frontier after landing
      have hfi : i ∈ ({ st with
          main := st.main.push i
          mainSet := st.mainSet.insert i
          snaps := st.snaps.insert i (st.landMap i o.deps)
          head := (st.landHead i o.deps (st.landMap i o.deps)).1
          headIs := (st.landHead i o.deps (st.landMap i o.deps)).2 } : FState).frontier := by
        rw [mem_frontier]
        refine ⟨(hmemM i).2 (.inr rfl), fun j hj oj hoj hij => ?_⟩
        rcases (hmemM j).1 hj with hj | rfl
        · exact hni' (I.mainDeps j hj oj hoj i hij)
        · rw [hc] at hoj; cases hoj
          exact I.ancIrr j ((I.ancEq j o hc j).2 ⟨j, hij, .inl rfl⟩)
      intro c hc'
      rcases (hmemM c).1 hc' with hc' | rfl
      · obtain ⟨f, hf, hcf⟩ := I.cover c hc'
        have hfm := (mem_frontier st f).1 hf
        by_cases hfd : f ∈ o.deps
        · refine ⟨i, hfi, .inr ?_⟩
          show c ∈ st.env.anc.getD i {}
          rw [I.ancEq i o hc]
          rcases hcf with rfl | hcf
          · exact ⟨c, hfd, .inl rfl⟩
          · exact ⟨f, hfd, .inr hcf⟩
        · refine ⟨f, ?_, hcf⟩
          rw [mem_frontier]
          refine ⟨(hmemM f).2 (.inl hfm.1), fun j hj oj hoj => ?_⟩
          rcases (hmemM j).1 hj with hj | rfl
          · exact hfm.2 j hj oj hoj
          · rw [hc] at hoj; cases hoj; exact hfd
      · exact ⟨c, hfi, .inl rfl⟩
    · intro j hj
      show j ∈ (st.main.push i).toList
      rw [hmemM]
      change (st.snaps.insert i (st.landMap i o.deps)).contains j = true at hj
      rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at hj
      rcases hj with rfl | hj
      · exact .inr rfl
      · exact .inl (I.snapKeys j hj)
    · intro p x
      change x ∈ frcIds p ((st.landHead i o.deps (st.landMap i o.deps)).1.get p) ↔
        ∃ c ∈ (st.main.push i).toList, x ∈ st.idsAt c p
      rw [(I.landHead_get hr hc p).2.2, I.headIds]
      simp only [hmemM]
      constructor
      · rintro (⟨c, hc', h⟩ | h)
        · exact ⟨c, .inl hc', h⟩
        · exact ⟨i, .inr rfl, h⟩
      · rintro ⟨c, hc' | rfl, h⟩
        · exact .inl ⟨c, hc', h⟩
        · exact .inr h
    · intro j hj p x
      change x ∈ frcIds p (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get p) ↔
        ∃ c, (c = j ∨ c ∈ st.env.anc.getD j {}) ∧ x ∈ st.idsAt c p
      rw [snapAt_insert]
      split
      · next hij =>
        subst hij
        rw [(I.landMap_get hr hc p).2.2]
        constructor
        · rintro (⟨d, hd, h⟩ | h)
          · obtain ⟨c, hcd, hxc⟩ := (I.snapIds d (hdm d hd) p x).1 h
            refine ⟨c, .inr ((I.ancEq i o hc c).2 ⟨d, hd, hcd⟩), hxc⟩
          · exact ⟨i, .inl rfl, h⟩
        · rintro ⟨c, rfl | hca, h⟩
          · exact .inr h
          · obtain ⟨d, hd, hcd⟩ := (I.ancEq i o hc c).1 hca
            exact .inl ⟨d, hd, (I.snapIds d (hdm d hd) p x).2 ⟨c, hcd, h⟩⟩
      · next hij =>
        have hj' : j ∈ st.main.toList := by
          rcases (hmemM j).1 hj with h | h
          · exact h
          · exact absurd h.symm hij
        exact I.snapIds j hj' p x
    · exact (I.landHead_get hr hc []).2.1.2
    · intro j x hx
      change x ∈ (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get []).treeOps.toList at hx
      rw [snapAt_insert] at hx
      split at hx
      · exact (I.landMap_get hr hc []).2.1.2 x hx
      · exact I.snapTree j x hx
    · intro p; exact (I.landHead_get hr hc p).2.1.1
    · intro j p
      change SnapOK st.env p (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get p)
      rw [snapAt_insert]
      split
      · exact (I.landMap_get hr hc p).2.1.1
      · exact I.snapOK j p
    · intro h hh
      obtain ⟨rfl, hm⟩ := I.landHead_is hh
      refine ⟨(hmemM h).2 (.inr rfl), fun p => ?_⟩
      change (st.landHead h o.deps (st.landMap h o.deps)).1.get p =
        ((st.snaps.insert h (st.landMap h o.deps)).getD h {}).get p
      rw [snapAt_insert, if_pos rfl, hm]
  · unfold EStore.land
    rw [I.find_some hr hc]
    simp only
    rw [if_pos]
    refine ⟨by rw [hcid, hr.main]; exact hni', fun d hd => by rw [hr.main]; exact hdm d hd⟩
  · have hhead : ∀ p, (s.landC (st.expandChange o)).head.get p =
        RC.apply p ((st.expandChange o).opsAt p) (s.head.get p) := fun p =>
      EStore.landC_head hrun _ (fun d hd => by rw [hr.main]; exact hdm d hd)
        (fun p => I.fresh hr hc hni' p) p
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hr.store
    · show s.repo.main ++ [(st.expandChange o).id] = (st.main.push i).toList
      rw [hr.main, hcid, hmain']
    · intro p
      rw [hhead, hr.head]
      exact (I.landHead_get hr hc p).1.symm
    · intro j p
      rw [EStore.landC_snapAt]
      change _ = st.absRC p (((st.snaps.insert i (st.landMap i o.deps)).getD j {}).get p)
      rw [snapAt_insert, hcid]
      split
      · next hij =>
        subst hij
        rw [if_pos rfl, newSnap_eq_landSnap, (I.landMap_get hr hc p).1]
        rfl
      · next hij =>
        rw [if_neg (Ne.symm hij)]
        exact hr.snap j p

theorem sim_land_none_core {st : FState} {s : EStore} {i : ChangeId} (I : st.Inv) (hr : st.SRel s)
    (h : st.land i = none) : s.land i = none := by
  unfold EStore.land
  rcases land_none h with hc | ⟨o, hc, hcond⟩
  · rw [I.find_none hr hc]
  · rw [I.find_some hr hc]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hcond with hm | ⟨d, hd, hdm⟩
    · apply h1
      rw [show (st.expandChange o).id = i from I.chgId i o hc, hr.main]
      exact (I.mainSet i).1 hm
    · have := h2 d hd
      rw [hr.main] at this
      rw [(I.mainSet d).2 this] at hdm
      cases hdm

end FState

namespace FState

theorem inv_empty : (default : FState).Inv := by
  have hc : ∀ c : ChangeId, (default : FState).changes[c]? = none := fun c => by
    show ((∅ : Std.HashMap ChangeId CObj))[c]? = none
    simp
  have hcc : ∀ c : ChangeId, (default : FState).changes.contains c = false := fun c => by
    show (∅ : Std.HashMap ChangeId CObj).contains c = false
    simp
  have hanc : ∀ (c a : Nat), a ∉ (default : FState).env.anc.getD c {} := fun c a => by
    show a ∉ (∅ : Std.HashMap Nat NSet).getD c {}
    simp [Std.HashMap.getD_empty]
  have hhead : ∀ p, (default : FState).head.get p = FRC.empty p := fun p => by
    show (∅ : PMapF).getD p (FRC.empty p) = _
    simp
  have hsnap : ∀ i p, (default : FState).snapAt i p = FRC.empty p := fun i p => by
    show ((∅ : Std.HashMap ChangeId PMapF).getD i {}).getD p (FRC.empty p) = _
    simp
  have hnoids : ∀ p x, x ∉ frcIds p (FRC.empty p) := fun p x => by
    cases p <;> simp [frcIds, FRC.empty, FRC.treeOps, FRC.asLines, FL.empty, FL.ops]
  have hmain : (default : FState).main.toList = [] := rfl
  have hops : ∀ (i : Nat) (co : COp), (default : FState).env.ops[i]? = some co → False := fun i co h => by
    change ((∅ : Std.HashMap Nat COp))[i]? = some co at h
    simp at h
  have hmset : ∀ c, (default : FState).mainSet.contains c = true ↔ c ∈ (default : FState).main.toList :=
    fun c => by
      show (∅ : Std.HashSet ChangeId).contains c = true ↔ c ∈ (default : FState).main.toList
      rw [hmain]; simp
  have hsk : ∀ i, (default : FState).snaps.contains i = true → i ∈ (default : FState).main.toList :=
    fun i h => by
      change (∅ : Std.HashMap ChangeId PMapF).contains i = true at h
      simp at h
  have hhi : ∀ p x, x ∈ frcIds p ((default : FState).head.get p) ↔
      ∃ c ∈ (default : FState).main.toList, x ∈ (default : FState).idsAt c p := fun p x => by
    rw [hhead, hmain]; simp [hnoids p x]
  have hord : ∀ c, c ∈ (default : FState).storeOrder.toList ↔ (default : FState).changes.contains c = true :=
    fun c => by
      rw [hcc c]
      show c ∈ ([] : List ChangeId) ↔ false = true
      simp
  exact {
    ordNodup := List.nodup_nil
    ordMem := hord
    chgId := fun c o h => by rw [hc] at h; cases h
    treeIds := fun c o h => by rw [hc] at h; cases h
    lineIds := fun c o h => by rw [hc] at h; cases h
    treeOps := fun c o h => by rw [hc] at h; cases h
    lineKeys := fun c o h => by rw [hc] at h; cases h
    ancReg := fun c a h => absurd h (hanc c a)
    ancNone := fun c a _ => hanc c a
    ancIrr := fun c => hanc c c
    ancEq := fun c o h => by rw [hc] at h; cases h
    envWF := fun i o h => (hops i o h).elim
    opsReg := fun c o h => by rw [hc] at h; cases h
    opsChg := fun i co h => (hops i co h).elim
    idsNodup := List.nodup_nil
    nextId := rfl
    nextChange := rfl
    mainNodup := List.nodup_nil
    mainSet := hmset
    mainReg := fun c h => by rw [hmain] at h; cases h
    mainDeps := fun c h => by rw [hmain] at h; cases h
    mainAnc := fun c h => by rw [hmain] at h; cases h
    cover := fun c h => by rw [hmain] at h; cases h
    snapKeys := hsk
    headIds := hhi
    snapIds := fun i h => by rw [hmain] at h; cases h
    headTree := fun x hx => by rw [hhead] at hx; simp [FRC.empty, FRC.treeOps] at hx
    snapTree := fun i x hx => by rw [hsnap] at hx; simp [FRC.empty, FRC.treeOps] at hx
    headOK := fun p => by rw [hhead]; exact (fok_empty _ p).1
    snapOK := fun i p => by rw [hsnap]; exact (fok_empty _ p).1
    headIs := fun h hh => by cases hh }

end FState

end Mochi.Impl.Fast
