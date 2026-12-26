import Mochi.Impl.Fast.Proof.StoreInv

/-!
# Abstraction of fast snapshots, under the invariant

The expansion `exLine` is faithful on the ops at a key (`exOK`), a change's
registered line ops expand to its reference ops (`exId_lineIds`), and its
tree cache is its reference tree ops (`treeOps_eq`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.SnapBuild

theorem filterMap_eq_of_getElem {α β} (f : α → Option β) : ∀ (L : List α) (L' : List β)
    (h : L.length = L'.length), (∀ j (hj : j < L.length), f L[j] = some (L'[j]'(h ▸ hj))) →
    L.filterMap f = L'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, b :: L', h, hf => by
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [List.filterMap_cons, h0]
    simp only [List.cons.injEq, true_and]
    exact filterMap_eq_of_getElem f L L' (by simpa using h) fun j hj => hf (j + 1) (by simpa using hj)

namespace FState

theorem get_of_contains {st : FState} {c : ChangeId} (h : st.changes.contains c = true) :
    ∃ o, st.changes[c]? = some o := by
  rw [Std.HashMap.contains_eq_isSome_getElem?] at h; exact Option.isSome_iff_exists.1 h

theorem base_cons (st : FState) (c : ChangeId) (k : String) (ks : List String) :
    st.base c (k :: ks) = sortIds ((st.env.anc.getD c {}).toList.flatMap (st.lineIds · (k :: ks))) := rfl

theorem expandChange_lines (st : FState) (o : CObj) (k : String) (ks : List String) :
    ((st.expandChange o).opsAt (k :: ks) : List Lines.Op) =
      lineExp (st.base o.id (k :: ks)) (atKey o.edits (k :: ks)) := by
  show (editsAt (o.expandEdits (st.base o.id) [] o.edits) (k :: ks) : List Lines.Op) = _
  rw [editsAt_expand_lines, atKey_nil, List.map_nil, List.append_nil]

theorem expandChange_tree (st : FState) (o : CObj) :
    ((st.expandChange o).opsAt [] : List Tree.Op) = treeExp (st.base o.id []) (atKey o.edits []) := by
  show (editsAt (o.expandEdits (st.base o.id) [] o.edits) [] : List Tree.Op) = _
  rw [editsAt_expand_tree, atKey_nil, List.map_nil, List.reverse_nil, List.nil_append]

variable {st : FState} (I : st.Inv)
include I

/-- A change's registered line ops expand to its reference ops. -/
theorem Inv.exId_lineIds {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) (k : String)
    (ks : List String) :
    (st.lineIds c (k :: ks)).filterMap (exId st.env (st.exLine (k :: ks))) =
      ((st.expandChange o).opsAt (k :: ks) : List Lines.Op) := by
  rw [expandChange_lines, I.chgId c o hc, I.lineIds c o hc]
  apply filterMap_eq_of_getElem _ _ _ (by simp [lineExp_length])
  intro j hj
  simp only [List.getElem_map]
  have hj' : j < (atKey o.edits (k :: ks)).length := by simpa using hj
  rw [exId, I.opsReg c o hc k ks j hj', Option.map_some, lineExp_get _ _ j hj']
  simp only [exLine, Option.some.injEq]
  rw [I.lineIds c o hc, ← List.map_take]

theorem Inv.treeOps_eq {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) :
    (st.treeOps.getD c #[]).toList = ((st.expandChange o).opsAt [] : List Tree.Op) := by
  rw [expandChange_tree, I.treeOps c o hc, I.chgId c o hc]

/-- Line ids at a key belong to one change, at one position. -/
theorem Inv.lineIds_uniq {c c' : ChangeId} {o o' : CObj} (hc : st.changes[c]? = some o)
    (hc' : st.changes[c']? = some o') {k : String} {ks : List String} {k' : String} {ks' : List String}
    {x : Nat} (hx : x ∈ st.lineIds c (k :: ks)) (hx' : x ∈ st.lineIds c' (k' :: ks')) : c = c' := by
  rw [I.lineIds c o hc] at hx
  rw [I.lineIds c' o' hc'] at hx'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', he', hid⟩ := List.mem_map.1 hx'
  exact (I.uniq hc hc' (atKey_sub he).1 (atKey_sub he').1 hid.symm).1

theorem Inv.lineIds_nodup {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) (k : String)
    (ks : List String) : (st.lineIds c (k :: ks)).Nodup := by
  rw [I.lineIds c o hc]; exact atKey_nodup (I.edits_nodup hc) _

/-- The registered compact op of a line id. -/
theorem Inv.op_of_lineIds {c : ChangeId} {o : CObj} (hc : st.changes[c]? = some o) {k : String}
    {ks : List String} {x : Nat} (hx : x ∈ st.lineIds c (k :: ks)) :
    ∃ j, ∃ h : j < (atKey o.edits (k :: ks)).length, ((atKey o.edits (k :: ks))[j]).id = x ∧
      st.env.ops[x]? = some ⟨x, ((atKey o.edits (k :: ks))[j]).lraw, c, j⟩ := by
  obtain ⟨j, hj, hjx⟩ := I.mem_lineIds hc hx
  refine ⟨j, hj, hjx, ?_⟩
  have := I.opsReg c o hc k ks j hj
  rw [hjx] at this; exact this

/-- At a key, the expansion is faithful on the ops of the store there. -/
theorem Inv.exOK {k : String} {ks : List String} {l : List Nat}
    (hl : ∀ x ∈ l, ∃ c o, st.changes[c]? = some o ∧ x ∈ st.lineIds c (k :: ks)) :
    ExOK st.env (st.exLine (k :: ks)) l where
  mem i hi := by
    obtain ⟨c, o, hc, hx⟩ := hl i hi
    obtain ⟨j, hj, _, ho⟩ := I.op_of_lineIds hc hx
    exact ⟨_, ho, rfl⟩
  id _ := rfl
  raw _ := rfl
  hb i hi j hj a b ha hb := by
    obtain ⟨c, o, hc, hxi⟩ := hl i hi
    obtain ⟨c', o', hc', hxj⟩ := hl j hj
    obtain ⟨ji, hji, hji1, hoi⟩ := I.op_of_lineIds hc hxi
    obtain ⟨jj, hjj, hjj1, hoj⟩ := I.op_of_lineIds hc' hxj
    rw [ha] at hoi; cases hoi
    rw [hb] at hoj; cases hoj
    simp only [Env.hb, exLine, Lines.hb, base_cons]
    have hidx : ∀ {L : List Nat} (hn : L.Nodup) {a b : Nat} (ha : a < L.length) (hb : b ≤ L.length),
        L[a] ∈ L.take b ↔ a < b := by
      intro L hn a b ha hb
      constructor
      · intro hm
        obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.1 hm
        rw [List.getElem_take] at he
        have := (List.Nodup.getElem_inj hn).1 he
        simp at hm; omega
      · intro hab
        exact List.mem_iff_getElem.2 ⟨a, by simp; omega, by rw [List.getElem_take]⟩
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem, List.mem_append, mem_sortIds, List.mem_flatMap, Std.TreeSet.mem_toList,
      Std.TreeSet.contains_iff_mem]
    constructor
    · rintro (⟨rfl, hlt⟩ | hanc)
      · right
        rw [hc] at hc'; cases hc'
        have hL := I.lineIds_nodup hc k ks
        rw [I.lineIds c o hc] at hL ⊢
        have e1 := hidx hL (a := ji) (b := jj) (by simpa using hji) (by simpa using Nat.le_of_lt hjj)
        simp only [List.getElem_map, hji1] at e1
        exact e1.2 hlt
      · left
        exact ⟨c, hanc, hxi⟩
    · rintro (⟨d, hd, hxd⟩ | hm)
      · right
        have hcd : st.changes.contains d = true := I.ancReg _ _ hd
        obtain ⟨od, hod⟩ := get_of_contains hcd
        have := I.lineIds_uniq hc hod hxi hxd
        subst this; exact hd
      · left
        have hm' : i ∈ st.lineIds c' (k :: ks) := List.mem_of_mem_take hm
        have hcc := I.lineIds_uniq hc hc' hxi hm'
        subst hcc
        rw [hc] at hc'; cases hc'
        refine ⟨rfl, ?_⟩
        have hL := I.lineIds_nodup hc k ks
        rw [I.lineIds c o hc] at hL hm
        have e1 := hidx hL (a := ji) (b := jj) (by simpa using hji) (by simpa using Nat.le_of_lt hjj)
        simp only [List.getElem_map, hji1] at e1
        exact e1.1 hm

/-- Tree ops of the store are determined by their ids. -/
theorem Inv.treeOp_uniq {x y : Tree.Op}
    (hx : ∃ c, st.changes.contains c = true ∧ x ∈ (st.treeOps.getD c #[]).toList)
    (hy : ∃ c, st.changes.contains c = true ∧ y ∈ (st.treeOps.getD c #[]).toList)
    (hid : x.id = y.id) : x = y := by
  obtain ⟨c, hc, hx⟩ := hx
  obtain ⟨c', hc', hy⟩ := hy
  obtain ⟨o, ho⟩ := get_of_contains hc
  obtain ⟨o', ho'⟩ := get_of_contains hc'
  rw [I.treeOps c o ho] at hx
  rw [I.treeOps c' o' ho'] at hy
  have hxe : x.id ∈ (atKey o.edits []).map (·.id) := by
    rw [← treeExp_ids (st.base c [])]; exact List.mem_map_of_mem hx
  have hye : y.id ∈ (atKey o'.edits []).map (·.id) := by
    rw [← treeExp_ids (st.base c' [])]; exact List.mem_map_of_mem hy
  obtain ⟨e, he, hex⟩ := List.mem_map.1 hxe
  obtain ⟨e', he', hey⟩ := List.mem_map.1 hye
  have hcc := (I.uniq ho ho' (atKey_sub he).1 (atKey_sub he').1 (hex.trans (hid.trans hey.symm))).1
  subst hcc
  rw [ho] at ho'; cases ho'
  have hn : ((treeExp (st.base c []) (atKey o.edits [])).map (·.id)).Nodup := by
    rw [treeExp_ids]; exact atKey_nodup (I.edits_nodup ho) _
  exact SnapList.nodup_map_inj hn hx hy hid

end FState

theorem tapply_ids_nodup : ∀ (l : List Tree.Op) (s : TSnap), (s.ops.map (·.id)).Nodup →
    (∀ x ∈ s.ops ++ l, ∀ y ∈ s.ops ++ l, x.id = y.id → x = y) →
    ((TSnap.apply l s).ops.map (·.id)).Nodup
  | [], _, h, _ => h
  | x :: l, s, h, hu => by
    rw [FRC.tapply_cons]
    by_cases hc : s.ops.contains x = true
    · rw [if_pos hc]
      exact tapply_ids_nodup l s h fun a ha b hb => hu a (by
        rcases List.mem_append.1 ha with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (.tail _ h)) b (by
        rcases List.mem_append.1 hb with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (.tail _ h))
    · rw [if_neg hc]
      apply tapply_ids_nodup l _
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h, by simp, fun a ha b hb => ?_⟩
        simp at hb; subst hb
        intro hab
        obtain ⟨y, hy, hye⟩ := List.mem_map.1 ha
        have := hu y (List.mem_append_left _ hy) x (List.mem_append_right _ (.head _)) (hye.trans hab)
        subst this
        exact hc (List.contains_iff_mem.2 hy)
      · intro a ha b hb
        simp only [List.append_assoc, List.singleton_append] at ha hb
        exact hu a ha b hb

end Mochi.Impl.Fast
