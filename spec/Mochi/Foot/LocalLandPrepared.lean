import Mochi.Shell.LocalLandRead
import Mochi.Foot.ReplyTabPlan

/-! A one-shot client's land uses the same prepared reader and key cache as
its mapped daemon. All equalities preserve the caller's provenance parameter. -/
namespace Mochi.Foot.LocalLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

@[noinline] def snapshot (D : RdTables) (tm : Option Mmap) (objects : Thunk ByteArray)
    (lb : ByteArray) : RdMachine.SnapF :=
  let data := fusedData D tm
  ⟨objects,.empty,lb,.ok data.store⟩

theorem snapshot_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm) :
    snapshot D tm objects lb = clientSnapTexts D tm objects lb := by
  simp only [snapshot,fusedData_eq]
  change (⟨objects,.empty,lb,.ok (preparedCompact D tm)⟩ : RdMachine.SnapF) = _
  rw [compactStore_eq hl I hD hT]
  rfl

/-- Retain the tree replay shared by flat-table construction, snapshot checks,
and the post-landing reply. Other keys keep their per-file lifetime. -/
@[noinline] def treeReader (cache : KeyCache) (R : Rd) : Rd :=
  let trees : Thunk (Std.HashMap Nat FRC) := Thunk.mk fun _ => snapshotMapKeys cache R treePath
  let K := snapshotKeysReader cache R
  {K with snap := fun i p => match p with
    | [] => if R.main.contains i then trees.get.getD i (FRC.empty []) else R.snap i []
    | _::_ => K.snap i p}

 theorem treeReader_eq (cache : KeyCache) (R : Rd) :
    treeReader cache R = snapshotKeysReader cache R := by
  unfold treeReader
  have hs : (fun i p => match p with
    | [] => if R.main.contains i then (snapshotMapKeys cache R treePath).getD i (FRC.empty []) else R.snap i []
    | _::_ => (snapshotKeysReader cache R).snap i p) = (snapshotKeysReader cache R).snap := by
    funext i p
    cases p <;> rfl
  dsimp only [Thunk.get]
  rw [hs]

@[noinline] def streamStore (D : StoreRd) : StoreRd :=
  {D with reads := tipRead D.reads}

 theorem streamStore_eq (D : StoreRd) : streamStore D = requestStore D := by
  simp only [streamStore,requestStore,memoHeads_eq]

@[noinline] def inner (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ =>
    ReplyTabPlan.nativePlan tab cache prov rows now req {S with rd := S.rd.map streamStore}
  | _ => UFlatRetry.plan tab cache prov rows now req S

 theorem inner_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    inner tab cache prov rows now req S = UFlatRetry.plan tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    case land ws ag it rd j =>
      simp only [inner,UFlatRetry.plan,
        RdMachine.keyLandSnapshot_eq cache S T h I hc]
      simp only [funext streamStore_eq]
      rw [RdMachine.memoSnapshotFor_eq S T h I]
      exact (ReplyTabPlan.nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I hc ht).trans
        (MappedWritePlan.nativePlan_eq tab cache prov rows now (.agent (.land ws ag it rd j) inp) S T h I ht)

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  ResolveSidesRd.addB req S.rd
    (ResolveSeen.reads req S.rd
      (ResolveAtomic.guardB req (inner tab cache prov rows now req S)))

 theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = clientPlanTab tab prov rows now req S := by
  unfold plan clientPlanTab
  rw [inner_eq tab cache prov rows now req S T h I hc ht]
  rw [UFlatRetry.plan_sound tab cache prov rows now req S T h I hc ht,
    RdMachine.planTableLandKeysU_sound tab ⟨{}⟩ prov rows now req S T h I
      (fun D _ => emptyKeyCache_valid D.reads) ht]

theorem fused_keys_valid (D : RdTables) (tm : Option Mmap) :
    (fusedData D tm).keys.Valid (fusedData D tm).store.reads := by
  rw [fusedData_eq]
  exact RdMachine.preparedCompact_keys_valid D tm

 theorem prepared_plan_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (tab : Option TabI) (ht : TabIFor st tab) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    plan tab (fusedData D tm).keys prov rows now req (snapshot D tm objects lb) =
      clientPlanTab tab prov rows now req (clientSnap D objects lb) := by
  have hs : snapshot D tm objects lb = clientSnap D objects lb := by
    rw [snapshot_eq hl I hD hT,clientSnapTexts_eq D tm objects lb hT]
  have hc : (fusedData D tm).keys.Valid (clientStore D).reads := by
    have hc := fused_keys_valid D tm
    rw [fusedData_eq] at hc
    change (preparedCompactData D tm).keys.Valid (preparedCompact D tm).reads at hc
    rw [compactStore_eq hl I hD hT,clientStoreTexts_eq D tm hT] at hc
    simpa only [fusedData_eq] using hc
  rw [hs]
  apply plan_eq tab (fusedData D tm).keys prov rows now req _ (loadedSnap objects lb)
    (clientSnap_rel hl I hD) (invSnap_loadedSnap hl I)
  · intro D' he
    cases he
    exact hc
  · intro s hs
    rw [loadedSnap,hl] at hs
    cases hs
    exact ht

 theorem prepared_tree_plan_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (tab : Option TabI) (ht : TabIFor st tab) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    (let data := fusedData D tm
     let R := treeReader data.keys data.store.reads
     plan tab data.keys prov rows now req
       ⟨objects,.empty,lb,.ok {data.store with reads := R}⟩) =
      clientPlanTab tab prov rows now req (clientSnap D objects lb) := by
  let data := fusedData D tm
  have hd : data.store = clientStoreTexts D tm := by
    change (fusedData D tm).store = _
    rw [fusedData_eq]
    exact compactStore_eq hl I hD hT
  have hr : data.store.reads.Agrees st := by
    rw [hd]
    exact (clientStoreTexts_agrees hl I hD hT).reads
  have hk : data.keys.Valid data.store.reads := fused_keys_valid D tm
  have he : treeReader data.keys data.store.reads = data.store.reads := by
    rw [treeReader_eq,snapshotKeysReader_eq hl I hr data.keys hk]
  dsimp only
  change plan tab data.keys prov rows now req
    ⟨objects,.empty,lb,.ok {data.store with reads := treeReader data.keys data.store.reads}⟩ = _
  rw [he]
  exact prepared_plan_eq hl I hD hT tab ht prov rows now req

#print axioms prepared_tree_plan_eq
#print axioms treeReader_eq
#print axioms streamStore_eq
#print axioms inner_eq
#print axioms fused_keys_valid
#print axioms prepared_plan_eq
#print axioms snapshot_eq
#print axioms plan_eq
end Mochi.Foot.LocalLand
