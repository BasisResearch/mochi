import Mochi.Impl.Fast.Proof.StoreStable

/-!
# Submitting simulates the reference submit

A submit adds a change and touches nothing the store's existing changes and
snapshots depend on (`*_old`: their ancestors, ops and expansions are
unchanged, because the new change is not an ancestor of anything and its op ids
are fresh); the new change's caches are its expansion under the new state.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), flatMap_congr' fun x hx => h x (.tail _ hx)]

theorem filterMap_congr' {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), filterMap_congr' fun x hx => h x (.tail _ hx)]

theorem lookup_map_keys {β} (f : Path → β) (p : Path) : ∀ (keys : List Path),
    (keys.map fun q => (q, f q)).lookup p = if p ∈ keys then some (f p) else none
  | [] => by simp
  | q :: keys => by
    rw [List.map_cons, List.lookup_cons, lookup_map_keys f p keys]
    by_cases h : p = q
    · subst h; simp
    · have : (p == q) = false := by simp [h]
      rw [this]; simp [h]

theorem mem_keysOf (o : CObj) (p : Path) : p ∈ keysOf o ↔ p ≠ [] ∧ ∃ e ∈ o.edits, e.key = p := by
  unfold keysOf
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hp⟩
    cases e with
    | tree => simp at hp
    | line k ks i r =>
      simp at hp
      exact ⟨hp ▸ List.cons_ne_nil _ _, _, he, by simp [hp]⟩
  · rintro ⟨hne, e, he, hk⟩
    refine ⟨e, he, ?_⟩
    cases e with
    | tree => simp at hk; exact absurd hk hne
    | line k ks i r => simp at hk ⊢; exact hk

theorem atKey_nil_of {es : List CEdit} {p : Path} (h : ∀ e ∈ es, e.key ≠ p) : atKey es p = [] := by
  unfold atKey
  exact List.filter_eq_nil_iff.2 fun e he => by simpa using h e he

theorem keys_flatMap_nodup (es : List CEdit) (hn : (es.map (·.id)).Nodup) :
    ∀ (keys : List Path), keys.Nodup → (keys.flatMap fun p => (atKey es p).map (·.id)).Nodup
  | [], _ => List.nodup_nil
  | p :: keys, hk => by
    rw [List.flatMap_cons]
    have hk' := List.nodup_cons.1 hk
    refine List.nodup_append.2 ⟨atKey_nodup hn p, keys_flatMap_nodup es hn keys hk'.2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨q, hq, ha'⟩ := List.mem_flatMap.1 hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e', he', hid⟩ := List.mem_map.1 ha'
    have := SnapList.nodup_map_inj hn (atKey_sub he).1 (atKey_sub he').1 hid.symm
    subst this
    have : p = q := (atKey_sub he).2.symm.trans (atKey_sub he').2
    subst this
    exact hk'.1 hq

namespace SubmitFacts

open FState

section
variable {st st' : FState} {o : CObj} (F : SubmitFacts st st' o)
include F

theorem ne {c : ChangeId} (hc : st.changes.contains c = true) : c ≠ o.id := by
  intro h; subst h; rw [F.fresh] at hc; cases hc

theorem chg_new : st'.changes[o.id]? = some o := by
  rw [F.changes, Std.HashMap.getElem?_insert_self]

theorem chg_old {c : ChangeId} (h : c ≠ o.id) : st'.changes[c]? = st.changes[c]? := by
  rw [F.changes, Std.HashMap.getElem?_insert]; simp [Ne.symm h]

theorem contains' (c : ChangeId) :
    st'.changes.contains c = true ↔ c = o.id ∨ st.changes.contains c = true := by
  rw [F.changes, Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq]
  exact or_congr_left eq_comm

theorem anc_old {c : ChangeId} (h : c ≠ o.id) :
    st'.env.anc.getD c {} = st.env.anc.getD c {} := by
  rw [F.anc, addChange_anc, if_neg (Ne.symm h)]

theorem mem_anc_new (a : ChangeId) :
    a ∈ st'.env.anc.getD o.id {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {} := by
  rw [F.anc]; exact mem_addChange _ _ _ a

theorem lineIds_old {c : ChangeId} (h : c ≠ o.id) (p : Path) :
    st'.lineIds c p = st.lineIds c p := by
  simp only [lineIds, F.lineOps, Std.HashMap.getD_insert, beq_iff_eq, Ne.symm h, if_false]

theorem treeIds_old {c : ChangeId} (h : c ≠ o.id) :
    st'.treeIds.getD c [] = st.treeIds.getD c [] := by
  simp only [F.treeIds, Std.HashMap.getD_insert, beq_iff_eq, Ne.symm h, if_false]

theorem treeOps_old {c : ChangeId} (h : c ≠ o.id) :
    st'.treeOps.getD c #[] = st.treeOps.getD c #[] := by
  simp only [F.treeOps, Std.HashMap.getD_insert, beq_iff_eq, Ne.symm h, if_false]

theorem lineOps_old {c : ChangeId} (h : c ≠ o.id) :
    st'.lineOps.getD c [] = st.lineOps.getD c [] := by
  simp only [F.lineOps, Std.HashMap.getD_insert, beq_iff_eq, Ne.symm h, if_false]

/-- The ancestors of an old change are old. -/
theorem anc_ne (I : st.Inv) {c a : ChangeId} (ha : a ∈ st.env.anc.getD c {}) : a ≠ o.id :=
  F.ne (I.ancReg c a ha)

theorem base_old (I : st.Inv) {c : ChangeId} (h : c ≠ o.id) (p : Path) : st'.base c p = st.base c p := by
  cases p with
  | nil =>
    simp only [base, F.anc_old h]
    congr 1
    exact flatMap_congr' fun a ha => F.treeIds_old (F.anc_ne I (Std.TreeSet.mem_toList.1 ha))
  | cons k ks =>
    simp only [base, F.anc_old h]
    congr 1
    exact flatMap_congr' fun a ha => F.lineIds_old (F.anc_ne I (Std.TreeSet.mem_toList.1 ha)) _

theorem expand_old (I : st.Inv) {c : ChangeId} {oc : CObj} (hc : st.changes[c]? = some oc) :
    st'.expandChange oc = st.expandChange oc := by
  have h := F.ne (I.contains_of hc)
  have hid := I.chgId c oc hc
  unfold expandChange
  rw [hid]
  congr 2
  funext p
  exact F.base_old I h p

theorem exLine_old (I : st.Inv) (p : Path) {co : COp} (hc : st.changes.contains co.chg = true) :
    st'.exLine p co = st.exLine p co := by
  have h := F.ne hc
  simp only [exLine, F.base_old I h, F.lineIds_old h]

/-- Ops of the old store are not the new change's. -/
theorem old_not_new (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) {x : Nat}
    (hx : x < st.nextId) : x ∉ lineIdsOf o := by
  intro hm
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨⟨i, r⟩, hir, rfl⟩ := List.mem_map.1 hm
  unfold lopsOf at hir
  obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 hir
  cases e with
  | tree => simp at hee
  | line k ks j r' =>
    simp at hee
    have := hfresh _ he
    simp at this
    omega

theorem absRC_old (I : st.Inv) (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) (p : Path) {X : FRC}
    (hX : st.RegF p X) : st'.absRC p X = st.absRC p X := by
  cases p with
  | nil => rfl
  | cons k ks =>
    show RC.lines (FL.abs _ _ _) = RC.lines (FL.abs _ _ _)
    unfold FL.abs
    congr 2
    apply filterMap_congr'
    intro x hx
    obtain ⟨c, oc, hc, hxc⟩ := hX x hx
    rw [exId, exId, F.opsOld x (F.old_not_new hfresh (I.lineIds_lt hc hxc))]
    cases hco : st.env.ops[x]? with
    | none => rfl
    | some co =>
      simp only [Option.map_some]
      rw [F.exLine_old I _ (I.opsChg x co hco).1]

theorem regF_old (I : st.Inv) {p : Path} {X : FRC} (hX : st.RegF p X) : st'.RegF p X := by
  cases p with
  | nil =>
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hX x hx
    exact ⟨c, (F.contains' c).2 (.inr hc), by rw [F.treeOps_old (F.ne hc)]; exact hxc⟩
  | cons k ks =>
    intro x hx
    obtain ⟨c, oc, hc, hxc⟩ := hX x hx
    have h := F.ne (I.contains_of hc)
    exact ⟨c, oc, by rw [F.chg_old h]; exact hc, by rw [F.lineIds_old h]; exact hxc⟩

theorem agree (I : st.Inv) (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) {k : String} {ks : List String}
    {x : Nat} (hx : ∃ c oc, st.changes[c]? = some oc ∧ x ∈ st.lineIds c (k :: ks)) :
    FL.Agree st.env st'.env x := by
  obtain ⟨c, oc, hc, hxc⟩ := hx
  refine ⟨F.opsOld x (F.old_not_new hfresh (I.lineIds_lt hc hxc)), fun co hco => ?_⟩
  exact F.anc_old (F.ne (I.opsChg x co hco).1)

theorem snapOK_old (I : st.Inv) (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) {p : Path} {X : FRC}
    (hX : st.FOK p X) : SnapOK st'.env p X := by
  cases p with
  | nil => exact hX.1
  | cons k ks =>
    exact ⟨FL.canon_congr I.envWF hX.1.1 fun q hq => F.agree I hfresh (hX.2 q hq), hX.1.2⟩

theorem lineIds_new (k : String) (ks : List String) :
    st'.lineIds o.id (k :: ks) = (atKey o.edits (k :: ks)).map (·.id) := by
  simp only [lineIds, F.lineOps, Std.HashMap.getD_insert_self, lookup_map_keys]
  split
  · simp [lopsOf_eq]
  · next h =>
    rw [atKey_nil_of fun e he hk => h ((mem_keysOf o _).2 ⟨List.cons_ne_nil _ _, e, he, hk⟩)]
    rfl

theorem anc_new_reg (I : st.Inv) (hdeps : ∀ d ∈ o.deps, st.changes.contains d = true) {a : ChangeId}
    (ha : a ∈ st'.env.anc.getD o.id {}) : st.changes.contains a = true := by
  obtain ⟨d, hd, rfl | ha⟩ := (F.mem_anc_new a).1 ha
  · exact hdeps _ hd
  · exact I.ancReg _ _ ha

theorem ancTree_eq (I : st.Inv) (hdeps : ∀ d ∈ o.deps, st.changes.contains d = true) :
    ancTreeOf st o = st'.base o.id [] := by
  unfold ancTreeOf
  simp only [base, F.anc]
  congr 1
  refine flatMap_congr' fun a ha => (F.treeIds_old (F.ne (F.anc_new_reg I hdeps ?_))).symm
  rw [F.anc]; exact Std.TreeSet.mem_toList.1 ha

theorem base_new_lines (I : st.Inv) (hdeps : ∀ d ∈ o.deps, st.changes.contains d = true) (k : String)
    (ks : List String) :
    st'.base o.id (k :: ks) = sortIds ((st'.env.anc.getD o.id {}).toList.flatMap (st.lineIds · (k :: ks))) := by
  simp only [base]
  congr 1
  exact flatMap_congr' fun a ha => F.lineIds_old (F.ne (F.anc_new_reg I hdeps (Std.TreeSet.mem_toList.1 ha))) _

theorem idsNew {i : Nat} (hi : i ∈ lineIdsOf o) :
    ∃ p ∈ keysOf o, ∃ k, ∃ h : k < (lopsOf o p).length, ((lopsOf o p)[k]).1 = i := by
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨p, hp, k, hk, rfl⟩

theorem keys_cons {p : Path} (hp : p ∈ keysOf o) : ∃ k ks, p = k :: ks := by
  obtain ⟨hne, _⟩ := (mem_keysOf o p).1 hp
  cases p with
  | nil => exact absurd rfl hne
  | cons k ks => exact ⟨k, ks, rfl⟩

theorem lineIdsOf_eq : lineIdsOf o = (keysOf o).flatMap fun p => (atKey o.edits p).map (·.id) := by
  unfold lineIdsOf
  refine flatMap_congr' fun p hp => ?_
  obtain ⟨k, ks, rfl⟩ := F.keys_cons hp
  rw [lopsOf_eq]; simp

theorem lineIdsOf_nodup (hnd : (o.edits.map CEdit.id).Nodup) : (lineIdsOf o).Nodup := by
  rw [F.lineIdsOf_eq]
  exact keys_flatMap_nodup _ hnd _ (SnapTree.nodup_eraseDups _)

theorem eds_old {c : ChangeId} (h : c ≠ o.id) : st'.eds c = st.eds c := by
  simp [eds, F.chg_old h]

theorem eds_new : st'.eds o.id = o.edits := by
  simp [eds, F.chg_new]

end

end SubmitFacts

namespace FState

theorem Inv.allIds_lt {st : FState} (I : st.Inv) {x : Nat} (hx : x ∈ st.allIds) : x < st.nextId := by
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨oc, hoc⟩ := get_of_contains ((I.ordMem c).1 hc)
  rw [I.eds_of hoc] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact I.id_lt hoc he

theorem idsAt_nil (st : FState) (c : ChangeId) : st.idsAt c [] = (st.treeOps.getD c #[]).toList.map (·.id) := rfl
theorem idsAt_cons (st : FState) (c : ChangeId) (k : String) (ks : List String) :
    st.idsAt c (k :: ks) = st.lineIds c (k :: ks) := rfl

end FState

open FState in
theorem submit_inv {st st' : FState} {o : CObj} (I : st.Inv) (F : SubmitFacts st st' o)
    (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) (hnd : (o.edits.map CEdit.id).Nodup)
    (hdeps : ∀ d ∈ o.deps, st.changes.contains d = true) : st'.Inv := by
  have hN : st.changes.contains o.id = false := F.fresh
  have hNo : o.id ∉ st.storeOrder.toList := fun h => by rw [(I.ordMem _).1 h] at hN; cases hN
  have hord : st'.storeOrder.toList = st.storeOrder.toList ++ [o.id] := by
    rw [F.storeOrder, Array.toList_push]
  have hlnd := F.lineIdsOf_nodup hnd
  have oldId : ∀ {c : ChangeId}, st.changes.contains c = true → c ≠ o.id := fun h => F.ne h
  have idsAtOld : ∀ {c : ChangeId}, c ≠ o.id → ∀ p, st'.idsAt c p = st.idsAt c p := by
    intro c hc p
    cases p with
    | nil => simp only [idsAt_nil, F.treeOps_old hc]
    | cons k ks => simp only [idsAt_cons, F.lineIds_old hc]
  have snapEq : ∀ i p, st'.snapAt i p = st.snapAt i p := by
    intro i p; simp only [snapAt, F.snaps]
  refine {
    ordNodup := ?_, ordMem := ?_, chgId := ?_, treeIds := ?_, lineIds := ?_, treeOps := ?_,
    lineKeys := ?_, ancReg := ?_, ancNone := ?_, ancIrr := ?_, ancEq := ?_, envWF := ?_,
    opsReg := ?_, opsChg := ?_, idsNodup := ?_, nextId := ?_, nextChange := ?_,
    mainNodup := ?_, mainSet := ?_, mainReg := ?_, mainDeps := ?_, mainAnc := ?_, cover := ?_,
    snapKeys := ?_, headIds := ?_, snapIds := ?_, headTree := ?_, snapTree := ?_,
    headOK := ?_, snapOK := ?_, headIs := ?_ }
  · rw [hord]
    exact List.nodup_append.2 ⟨I.ordNodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; exact fun e => hNo (e ▸ ha)⟩
  · intro c
    rw [hord, F.contains', List.mem_append, List.mem_singleton, I.ordMem]
    exact or_comm
  · intro c oc hc
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc; rfl
    · rw [F.chg_old h] at hc; exact I.chgId c oc hc
  · intro c oc hc
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc
      rw [F.treeIds, Std.HashMap.getD_insert_self]
    · rw [F.chg_old h] at hc; rw [F.treeIds_old h]; exact I.treeIds c oc hc
  · intro c oc hc k ks
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc; exact F.lineIds_new k ks
    · rw [F.chg_old h] at hc; rw [F.lineIds_old h]; exact I.lineIds c oc hc k ks
  · intro c oc hc
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc
      rw [F.treeOps, Std.HashMap.getD_insert_self, List.toList_toArray, F.ancTree_eq I hdeps]
    · rw [F.chg_old h] at hc; rw [F.treeOps_old h, F.base_old I h]; exact I.treeOps c oc hc
  · intro c oc hc p
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc
      rw [F.lineOps, Std.HashMap.getD_insert_self, List.map_map]
      simp only [Function.comp_def, List.map_id', mem_keysOf, List.mem_map]
    · rw [F.chg_old h] at hc; rw [F.lineOps_old h]; exact I.lineKeys c oc hc p
  · intro c a ha
    rw [F.contains']
    by_cases h : c = o.id
    · subst h; exact .inr (F.anc_new_reg I hdeps ha)
    · rw [F.anc_old h] at ha; exact .inr (I.ancReg c a ha)
  · intro c a hc
    have hc' : ¬ (c = o.id ∨ st.changes.contains c = true) := fun h => by
      rw [← F.contains'] at h; rw [h] at hc; cases hc
    have h1 : c ≠ o.id := fun h => hc' (.inl h)
    have h2 : st.changes.contains c = false := by
      cases h : st.changes.contains c
      · rfl
      · exact absurd (.inr h) hc'
    rw [F.anc_old h1]; exact I.ancNone c a h2
  · intro c
    by_cases h : c = o.id
    · subst h; intro hm
      have := F.anc_new_reg I hdeps hm
      rw [hN] at this; cases this
    · rw [F.anc_old h]; exact I.ancIrr c
  · intro c oc hc a
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc
      rw [F.mem_anc_new]
      constructor
      · rintro ⟨d, hd, h⟩; exact ⟨d, hd, by rw [F.anc_old (oldId (hdeps d hd))]; exact h⟩
      · rintro ⟨d, hd, h⟩; exact ⟨d, hd, by rw [F.anc_old (oldId (hdeps d hd))] at h; exact h⟩
    · rw [F.chg_old h] at hc
      rw [F.anc_old h, I.ancEq c oc hc]
      have hdreg : ∀ d ∈ oc.deps, d ≠ o.id := fun d hd =>
        oldId (I.ancReg c d ((I.ancEq c oc hc d).2 ⟨d, hd, .inl rfl⟩))
      constructor
      · rintro ⟨d, hd, h⟩; exact ⟨d, hd, by rw [F.anc_old (hdreg d hd)]; exact h⟩
      · rintro ⟨d, hd, h⟩; exact ⟨d, hd, by rw [F.anc_old (hdreg d hd)] at h; exact h⟩
  · intro i co hco
    by_cases hi : i ∈ lineIdsOf o
    · obtain ⟨p, hp, k, hk, rfl⟩ := F.idsNew hi
      rw [F.opsNew hlnd p hp k hk] at hco; cases hco; rfl
    · rw [F.opsOld i hi] at hco; exact I.envWF i co hco
  · intro c oc hc k ks j hj
    by_cases h : c = o.id
    · subst h; rw [F.chg_new] at hc; cases hc
      have hp : (k :: ks) ∈ keysOf o := (mem_keysOf o _).2
        ⟨List.cons_ne_nil _ _, _, (atKey_sub (List.getElem_mem hj)).1, (atKey_sub (List.getElem_mem hj)).2⟩
      have hj' : j < (lopsOf o (k :: ks)).length := by rw [lopsOf_eq]; simpa using hj
      have := F.opsNew hlnd _ hp j hj'
      simp only [lopsOf_eq, List.getElem_map] at this
      exact this
    · rw [F.chg_old h] at hc
      have hlt := I.id_lt hc (atKey_sub (List.getElem_mem hj)).1
      rw [F.opsOld _ (F.old_not_new hfresh hlt)]
      exact I.opsReg c oc hc k ks j hj
  · intro i co hco
    by_cases hi : i ∈ lineIdsOf o
    · obtain ⟨p, hp, k, hk, rfl⟩ := F.idsNew hi
      rw [F.opsNew hlnd p hp k hk] at hco; cases hco
      refine ⟨(F.contains' _).2 (.inl rfl), o, F.chg_new, ?_⟩
      obtain ⟨k', ks', rfl⟩ := F.keys_cons hp
      refine ⟨k', ks', ?_⟩
      have hm : ((lopsOf o (k' :: ks'))[k]).1 ∈ (lopsOf o (k' :: ks')).map (·.1) :=
        List.mem_map_of_mem (List.getElem_mem hk)
      have he : (lopsOf o (k' :: ks')).map (·.1) = (atKey o.edits (k' :: ks')).map (·.id) := by
        rw [lopsOf_eq, List.map_map]; rfl
      rw [he] at hm; exact hm
    · rw [F.opsOld i hi] at hco
      obtain ⟨h1, oc, hoc, h3⟩ := I.opsChg i co hco
      exact ⟨(F.contains' _).2 (.inr h1), oc, by rw [F.chg_old (oldId h1)]; exact hoc, h3⟩
  · have : st'.allIds = st.allIds ++ o.edits.map (·.id) := by
      unfold allIds
      rw [hord, List.flatMap_append, List.flatMap_singleton, F.eds_new]
      congr 1
      exact flatMap_congr' fun c hc => by rw [F.eds_old (oldId ((I.ordMem c).1 hc))]
    rw [this]
    refine List.nodup_append.2 ⟨I.idsNodup, hnd, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    have := I.allIds_lt ha
    have := hfresh e he
    omega
  · have : st'.allUsed = st.allUsed ++ FState.idsOf o := by
      unfold allUsed
      rw [hord, List.flatMap_append, List.flatMap_singleton, F.chg_new]
      simp only [Option.map_some, Option.getD_some]
      congr 1
      exact flatMap_congr' fun c hc => by rw [F.chg_old (oldId ((I.ordMem c).1 hc))]
    rw [F.nextId, this, List.foldl_append, I.nextId, Nat.add_sub_cancel]
  · rw [F.nextChange, hord, List.foldl_append, I.nextChange]
    simp only [List.foldl_cons, List.foldl_nil]
    exact Nat.add_max_add_right _ _ 1
  · rw [F.main]; exact I.mainNodup
  · intro c; rw [F.mainSet, F.main]; exact I.mainSet c
  · intro c hc; rw [F.main] at hc; exact (F.contains' c).2 (.inr (I.mainReg c hc))
  · intro c hc oc hoc d hd
    rw [F.main] at hc ⊢
    rw [F.chg_old (oldId (I.mainReg c hc))] at hoc
    exact I.mainDeps c hc oc hoc d hd
  · intro c hc a ha
    rw [F.main] at hc ⊢
    rw [F.anc_old (oldId (I.mainReg c hc))] at ha
    exact I.mainAnc c hc a ha
  · intro c hc
    rw [F.main] at hc
    obtain ⟨f, hf, h⟩ := I.cover c hc
    have hfm := ((mem_frontier st f).1 hf)
    refine ⟨f, (mem_frontier st' f).2 ⟨by rw [F.main]; exact hfm.1, fun i hi oi hoi => ?_⟩, ?_⟩
    · rw [F.main] at hi
      rw [F.chg_old (oldId (I.mainReg i hi))] at hoi
      exact hfm.2 i hi oi hoi
    · rw [F.anc_old (oldId (I.mainReg f hfm.1))]; exact h
  · intro i hi; rw [F.snaps] at hi; rw [F.main]; exact I.snapKeys i hi
  · intro p x
    rw [F.head, F.main, I.headIds p x]
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rw [idsAtOld (oldId (I.mainReg c hc))]; exact h⟩
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rw [idsAtOld (oldId (I.mainReg c hc))] at h; exact h⟩
  · intro i hi p x
    rw [F.main] at hi
    rw [snapEq, I.snapIds i hi p x, F.anc_old (oldId (I.mainReg i hi))]
    have hreg : ∀ c, (c = i ∨ c ∈ st.env.anc.getD i {}) → c ≠ o.id := by
      rintro c (rfl | hc)
      · exact oldId (I.mainReg c hi)
      · exact oldId (I.ancReg _ _ hc)
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rw [idsAtOld (hreg c hc)]; exact h⟩
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rw [idsAtOld (hreg c hc)] at h; exact h⟩
  · intro x hx
    rw [F.head] at hx
    obtain ⟨c, hc, h⟩ := I.headTree x hx
    exact ⟨c, (F.contains' c).2 (.inr hc), by rw [F.treeOps_old (oldId hc)]; exact h⟩
  · intro i x hx
    rw [snapEq] at hx
    obtain ⟨c, hc, h⟩ := I.snapTree i x hx
    exact ⟨c, (F.contains' c).2 (.inr hc), by rw [F.treeOps_old (oldId hc)]; exact h⟩
  · intro p; rw [F.head]; exact F.snapOK_old I hfresh (I.head_fok p)
  · intro i p; rw [snapEq]; exact F.snapOK_old I hfresh (I.snap_fok i p)
  · intro h hh
    rw [F.headIs] at hh
    obtain ⟨h1, h2⟩ := I.headIs h hh
    refine ⟨by rw [F.main]; exact h1, fun p => ?_⟩
    rw [F.head, snapEq]; exact h2 p

open FState in
theorem sim_submit_core {st st' : FState} {s : EStore} {o : CObj} (I : st.Inv) (hr : st.SRel s)
    (hfresh : ∀ e ∈ o.edits, st.nextId ≤ e.id) (hnd : (o.edits.map CEdit.id).Nodup)
    (hdeps : ∀ d ∈ o.deps, st.changes.contains d = true) (h : st.submit o = some st') :
    st'.Inv ∧ ∃ s', s.submit (st'.expandChange o) = some s' ∧ st'.SRel s' := by
  have F := submit_facts h
  have I' := submit_inv I F hfresh hnd hdeps
  refine ⟨I', { s with repo := { s.repo with store := s.repo.store ++ [st'.expandChange o] } }, ?_, ?_⟩
  · unfold EStore.submit
    rw [if_neg]
    intro hm
    rw [hr.store] at hm
    obtain ⟨c', hc', hid⟩ := List.mem_map.1 hm
    obtain ⟨c, hc, hcm⟩ := List.mem_filterMap.1 hc'
    obtain ⟨oc, hoc, rfl⟩ := Option.map_eq_some_iff.1 hcm
    have : c = o.id := by
      have := I.chgId c oc hoc
      rw [← this]; exact hid
    exact F.ne (I.contains_of hoc) this
  · have hord : st'.storeOrder.toList = st.storeOrder.toList ++ [o.id] := by
      rw [F.storeOrder, Array.toList_push]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show s.repo.store ++ [st'.expandChange o] = _
      rw [hord, List.filterMap_append, hr.store]
      simp only [List.filterMap_cons, List.filterMap_nil, F.chg_new, Option.map_some]
      congr 1
      refine filterMap_congr' fun c hc => ?_
      obtain ⟨oc, hoc⟩ := get_of_contains ((I.ordMem c).1 hc)
      rw [F.chg_old (F.ne (I.contains_of hoc)), hoc]
      simp only [Option.map_some]
      rw [F.expand_old I hoc]
    · show s.repo.main = _
      rw [F.main]; exact hr.main
    · intro p
      show s.head.get p = _
      rw [F.head, hr.head, F.absRC_old I hfresh p (I.head_fok p).2]
    · intro i p
      show s.snapAt i p = _
      have : st'.snapAt i p = st.snapAt i p := by simp only [snapAt, F.snaps]
      rw [this, hr.snap, F.absRC_old I hfresh p (I.snap_fok i p).2]

end Mochi.Impl.Fast
