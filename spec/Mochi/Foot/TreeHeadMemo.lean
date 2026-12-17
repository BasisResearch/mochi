import Mochi.Foot.TreeJoinMemo
/-! Reuse canonical head operation records in historical trees. Uniqueness
and head coverage follow from the existing invariant; ordering still follows
the original historical fold, including every predecessor list. -/
namespace Mochi.Foot.TreeHeadMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
set_option maxHeartbeats 2000000

theorem tree_unique {st : FState} (I : st.Inv) {i j : Nat} {a b : Tree.Op}
    (hi : st.changes.contains i = true) (hj : st.changes.contains j = true)
    (ha : a ∈ (st.treeOps.getD i #[]).toList) (hb : b ∈ (st.treeOps.getD j #[]).toList)
    (he : a.id = b.id) : a = b := by
  have hij := I.treeIds_uniq hi hj (List.mem_map.mpr ⟨a,ha,rfl⟩)
    (List.mem_map.mpr ⟨b,hb,he.symm⟩)
  subst j
  obtain ⟨o,ho⟩ := FState.get_of_contains hi
  have hn : ((st.treeOps.getD i #[]).toList.map (·.id)).Nodup := by
    rw [I.treeOps i o ho,treeExp_ids]
    exact atKey_nodup (I.edits_nodup ho) []
  exact SnapList.nodup_map_inj hn ha hb he

theorem in_head {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (i : Nat) (hi : i ∈ st.main.toList) (o : Tree.Op) (ho : o ∈ (topsOf R i).toList) :
    o ∈ (R.head treePath).treeOps.toList := by
  rw [topsOf_eq I hR (I.mainReg i hi)] at ho
  have hm := (I.headIds [] o.id).2 ⟨i,hi,List.mem_map.mpr ⟨o,ho,rfl⟩⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hac⟩ := I.headTree a ha
  have heq := tree_unique I hc (I.mainReg i hi) hac ho he
  subst a
  simpa only [hR.head,treePath] using ha

def pairs (R : Rd) : List (Nat × Tree.Op) :=
  (R.head treePath).treeOps.toList.map fun o => (o.id,o)
def pool (R : Rd) : Std.HashMap Nat Tree.Op := Std.HashMap.ofList (pairs R)

theorem pairs_distinct {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    (pairs R).Pairwise (fun a b => (a.1 == b.1) = false) := by
  have hn : ((R.head treePath).treeOps.toList.map (·.id)).Nodup := by
    rw [hR.head]
    exact (I.headOK []).2
  simpa only [pairs,List.pairwise_map,beq_eq_false_iff_ne] using
    (List.nodup_iff_pairwise_ne.mp hn)

theorem pool_get {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (o : Tree.Op) (ho : o ∈ (R.head treePath).treeOps.toList) : (pool R)[o.id]? = some o := by
  apply Std.HashMap.getElem?_ofList_of_mem (k := o.id) (by simp) (pairs_distinct I hR)
  exact List.mem_map.mpr ⟨o,ho,rfl⟩

theorem ids_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (i : Nat) (hi : st.changes.contains i = true) :
    ReportRd.idsKeys cache R i [] = (topsOf R i).toList.map (·.id) := by
  rw [ReportRd.idsKeys_eq cache R hc,topsOf_eq I hR hi]
  obtain ⟨o,ho⟩ := FState.get_of_contains hi
  simp only [ReportRd.ids,hR.obj,ho,Option.map_some,Option.getD_some,I.treeOps i o ho,treeExp_ids]

theorem gather_eq (xs : List Tree.Op) (m : Std.HashMap Nat Tree.Op)
    (h : ∀ o ∈ xs, m[o.id]? = some o) :
    (xs.map (·.id)).filterMap (fun i => m[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    simp only [List.map_cons,List.filterMap_cons,h o List.mem_cons_self]
    exact congrArg (List.cons o) (ih (fun x hx => h x (List.mem_cons_of_mem o hx)))

@[noinline] def ops (cache : KeyCache) (R : Rd) (memo : Thunk (Std.HashMap Nat Tree.Op)) (i : Nat) : Array Tree.Op :=
  if R.main.contains i then
    ((ReportRd.idsKeys cache R i []).filterMap fun id => memo.get[id]?).toArray
  else topsOf (snapshotTreeReader cache R) i

theorem ops_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) :
    ops cache R (Thunk.mk fun _ => pool R) = topsOf (snapshotTreeReader cache R) := by
  funext i
  unfold ops
  split
  · next hi =>
    have hm : i ∈ st.main.toList := by simpa [hR.main] using hi
    rw [ids_eq I hR cache hc i (I.mainReg i hm)]
    have hg := gather_eq (topsOf R i).toList (pool R)
      (fun o ho => pool_get I hR o (in_head I hR i hm o ho))
    change ((topsOf R i).toList.map (·.id) |>.filterMap (fun id => (pool R)[id]?) |>.toArray) = _
    rw [hg,Array.toArray_toList,snapshotTreeReader_eq cache R hc,topsOf_treeObjects]
  · rfl

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let memo := Thunk.mk fun _ => pool R
  let get := ops cache R memo
  let F := TreeJoinMemo.reader cache R
  {R with snap := fun i p => if p = treePath ∧ R.main.contains i then
    TreeJoinMemo.value ((TreeJoinMemo.table cache R get i).getD i TreeJoinMemo.empty) else F.snap i p}

theorem reader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : reader cache R = R := by
  have hget := ops_eq I hR cache hc
  have he : (fun i p => if p = treePath ∧ R.main.contains i then
      TreeJoinMemo.value ((TreeJoinMemo.table cache R (ops cache R (Thunk.mk fun _ => pool R)) i).getD i TreeJoinMemo.empty)
      else (TreeJoinMemo.reader cache R).snap i p) = R.snap := by
    funext i p
    split
    · next h =>
      obtain ⟨rfl,hi⟩ := h
      have ht := congrArg (fun Q : Rd => Q.snap i treePath) (TreeJoinMemo.reader_sound cache hl I hR hc)
      simp only [TreeJoinMemo.reader,hi,ite_true,treePath,LandTreeMemo.lookup_eq] at ht
      simpa only [hget,treePath] using ht
    · exact congrArg (fun Q : Rd => Q.snap i p) (TreeJoinMemo.reader_sound cache hl I hR hc)
  unfold reader
  dsimp only
  rw [he]

#print axioms tree_unique
#print axioms in_head
#print axioms pairs_distinct
#print axioms pool_get
#print axioms ids_eq
#print axioms gather_eq
#print axioms ops_eq
#print axioms reader_eq
end Mochi.Foot.TreeHeadMemo
