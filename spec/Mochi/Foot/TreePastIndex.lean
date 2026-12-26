import Mochi.Foot.TreePastSafe

/-! A small tree-id index, with its certificate derived from the existing
loaded-store invariant. It contains no expanded predecessor lists. -/
namespace Mochi.Foot.TreePastIndex
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def allEdits (R : Rd) : List CEdit :=
  R.storeOrder.toList.flatMap fun i => ((R.obj i).map (·.edits)).getD []

def edits (R : Rd) : List CEdit := atKey (allEdits R) []
def inode (e : CEdit) : Tree.Inode := Tree.Op.inode ⟨e.id,e.traw,[]⟩
def pairs (R : Rd) : List (Nat × Tree.Inode) := (edits R).map fun e => (e.id,inode e)
def index (R : Rd) : Std.HashMap Nat Tree.Inode := Std.HashMap.ofList (pairs R)

theorem edits_treeObjects (R : Rd) : edits (treeObjects R) = edits R := by
  simp only [edits,allEdits,atKey,List.filter_flatMap,treeObjects]
  congr 1
  funext i
  cases h : R.obj i <;> simp [treeObj,h,atKey,List.filter_filter]

theorem index_treeObjects (R : Rd) : index (treeObjects R) = index R := by
  simp only [index,pairs,edits_treeObjects]

theorem all_ids {R : Rd} {st : FState} (hR : R.Agrees st) :
    (allEdits R).map (·.id) = st.allIds := by
  simp only [allEdits,List.map_flatMap,hR.storeOrder,hR.obj,FState.allIds,FState.eds]

theorem edits_mem {R : Rd} {e : CEdit} (he : e ∈ edits R) :
    ∃ c ∈ R.storeOrder.toList, ∃ o, R.obj c = some o ∧ e ∈ o.edits ∧ e.key = [] := by
  obtain ⟨he,hk⟩ := atKey_sub he
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp he
  cases ho : R.obj c with
  | none => simp [ho] at he
  | some o => exact ⟨c,hc,o,ho,by simpa [ho] using he,hk⟩

theorem mem_edits {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {c : Nat} {o : CObj} (ho : st.changes[c]? = some o)
    {e : CEdit} (he : e ∈ atKey o.edits []) : e ∈ edits R := by
  obtain ⟨he,hk⟩ := atKey_sub he
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨c,?_,?_⟩,by simpa [hk]⟩
  · rw [hR.storeOrder]
    exact I.mem_storeOrder ho
  · simp only [hR.obj,ho,Option.map_some,Option.getD_some]
    exact he

theorem pairs_distinct {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    (pairs R).Pairwise (fun a b => (a.1 == b.1) = false) := by
  have hn : ((edits R).map (·.id)).Nodup := by
    apply List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
    rw [all_ids hR]
    exact I.idsNodup
  simpa only [pairs,List.pairwise_map,beq_eq_false_iff_ne] using
    (List.nodup_iff_pairwise_ne.mp hn)

theorem get_edit {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {c : Nat} {o : CObj} (ho : st.changes[c]? = some o)
    {e : CEdit} (he : e ∈ atKey o.edits []) : (index R)[e.id]? = some (inode e) := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := e.id) (by simp) (pairs_distinct I hR)
  exact List.mem_map.mpr ⟨e,mem_edits I hR ho he,rfl⟩

theorem bound {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    TreePastSafe.KeyBound (index R) st.nextId := by
  intro i f hi
  have hm : i ∈ index R := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hi])
  have hm' : i ∈ (pairs R).map Prod.fst := List.contains_iff_mem.mp (Std.HashMap.mem_ofList.mp hm)
  obtain ⟨p,hp,hpi⟩ := List.mem_map.mp hm'
  obtain ⟨e,he,hep⟩ := List.mem_map.mp hp
  obtain ⟨c,_,o,ho,he,_⟩ := edits_mem he
  rw [hR.obj] at ho
  have hid : e.id = i := by simpa [← hep] using hpi
  rw [← hid]
  exact I.id_lt ho he

theorem base_lt {st : FState} (I : st.Inv) (c : Nat) {i : Nat}
    (hi : i ∈ st.base c []) : i < st.nextId := by
  rw [FState.base,mem_sortIds] at hi
  obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨o,ho⟩ := FState.get_of_contains (I.ancReg c a (Std.TreeSet.mem_toList.mp ha))
  rw [I.treeIds a o ho] at hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  exact I.id_lt ho (atKey_sub he).1

theorem safe_op {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {c : Nat} {o : CObj} (ho : st.changes[c]? = some o)
    {x : Tree.Op} (hx : x ∈ (st.treeOps.getD c #[]).toList) :
    TreePastSafe.SafeOp (index R) st.nextId x := by
  obtain ⟨j,hj,rfl⟩ := Mochi.Forge.HeadTree.treeOp_shape I ho hx
  apply Or.inl
  constructor
  · exact get_edit I hR ho (List.getElem_mem hj)
  · intro i hi
    -- `past` is newest first: this change's own ids come before the base.
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
      exact I.id_lt ho (atKey_sub (List.mem_of_mem_take he)).1
    · exact base_lt I c hi

theorem head_safe {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    TreePastSafe.SafeFRC (index R) st.nextId (R.head []) := by
  intro x hx
  rw [hR.head] at hx
  obtain ⟨c,hc,hx⟩ := I.headTree x hx
  obtain ⟨o,ho⟩ := FState.get_of_contains hc
  exact safe_op I hR ho hx

theorem snap_safe {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    {i : Nat} (hi : i ∈ st.main.toList) :
    TreePastSafe.SafeFRC (index R) st.nextId (R.snap i []) := by
  intro x hx
  rw [hR.snap i hi] at hx
  obtain ⟨c,hc,hx⟩ := I.snapTree i x hx
  obtain ⟨o,ho⟩ := FState.get_of_contains hc
  exact safe_op I hR ho hx

#print axioms bound
#print axioms safe_op
#print axioms head_safe
end Mochi.Foot.TreePastIndex
