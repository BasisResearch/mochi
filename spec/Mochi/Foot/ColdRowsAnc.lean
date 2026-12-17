import Mochi.Foot.ColdRows
import Mochi.Forge.HeadDisk
namespace Mochi.Foot.ColdRowsAnc
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk
open Mochi.Impl.Fast.FState

def stale (R : Rd) (M : List ChangeId) (cid : ChangeId) (reads : List Path) : Bool :=
  match reads with
  | [] => false
  | rs@(_::_) =>
    let main := Std.HashSet.ofList M
    let past := (R.anc cid).getD {}
    rs.any fun p => (R.writers p).any fun i =>
      main.contains i && i != cid && !past.contains i

theorem has_eq {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (hk : ordOK st = true) {cid : ChangeId} (ha : cid ∈ st.storeOrder.toList) (i : ChangeId) :
    ((R.anc cid).getD {}).contains i =
      sideHas (ReplyRd.edges R) (sidePast (adjOf (ReplyRd.edges R)) (R.storeOrder.size+1) cid) i := by
  have hed : depPairs (Mochi.Forge.Thin.storeOfT st) = ReplyRd.edges R := by
    rw [ColdRows.edges_full hR,storeOfT_storeOf,depPairs_thin]
  rw [hR.anc,←Std.HashMap.getD_eq_getD_getElem?,anc_iff I hk ha,
    ←reachB_pastOf_of_ord I (ordOK_hord hk) ha,hed,sideHas_eq,reachA_eq]

theorem stale_eq {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (hk : ordOK st = true) {cid : ChangeId} (ha : cid ∈ st.storeOrder.toList)
    (M : List ChangeId) (reads : List Path) :
    stale R M cid reads = ColdRows.stale R (ReplyRd.edges R) M cid reads := by
  cases reads with
  | nil => rfl
  | cons p ps => simp only [stale,ColdRows.stale,has_eq I hR hk ha]

def fastRows (R : Rd) (bad : Array Bool) : List (ChangeId × List Flag) :=
  let main := R.main.toList
  main.zipIdx.flatMap fun (cid,k) => match R.obj cid with
    | none => []
    | some o => rowOf cid (flagList (stale R (main.take k) o.id o.reads) (bad[k]?.getD false))

theorem fastRows_eq {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (hk : ordOK st = true) (bad : Array Bool) : fastRows R bad = ColdRows.rows R bad := by
  unfold fastRows ColdRows.rows
  apply Mochi.Impl.Agent.flatMap_congr'
  intro ⟨cid,k⟩ hmem
  obtain ⟨_,hk',hcid⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add,Nat.sub_zero] at hk' hcid
  have hm : cid ∈ st.main.toList := by
    rw [←hR.main,hcid]
    exact List.getElem_mem hk'
  obtain ⟨o,ho⟩ := get_of_contains (I.mainReg cid hm)
  have ha : o.id ∈ st.storeOrder.toList := by
    rw [I.chgId cid o ho]
    exact (I.ordMem cid).2 (I.mainReg cid hm)
  simp only [hR.obj,ho]
  rw [stale_eq I hR hk ha]

def rows (cache : KeyCache) (R : Rd) (bad : Array Bool) : List (ChangeId × List Flag) :=
  if cachedGate cache R then fastRows R bad else ColdRows.rows R bad

theorem rows_eq {st : FState} (I : st.Inv) {R : Rd} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (bad : Array Bool) :
    rows cache R bad = ColdRows.rows R bad := by
  unfold rows
  split
  · next h =>
      have hg : hotGate st = true := by rwa [cachedGate_eq cache R hc,readGate_eq hR] at h
      simp only [hotGate,Bool.and_eq_true] at hg
      have hk : ordOK st = true := hg.1
      exact fastRows_eq I hR hk bad
  · rfl

#print axioms rows_eq
end Mochi.Foot.ColdRowsAnc
