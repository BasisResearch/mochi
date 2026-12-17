import Mochi.Foot.LocalRefreshResolveStream

/-! A new workspace's single-head refresh observes no historical landing rows.
Use the existing workspace-open projection theorem before building cold flags. -/
namespace Mochi.Foot.LocalRefreshResolveRows
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def fresh (data : PreparedCompact) (req : ReqB) : Bool :=
  match req with
  | .agent (.refresh ws _) _ =>
    !hasWorkspaceCached data.keys data.store.reads (wsId ws) &&
      (cachedFrontier data.keys data.store.reads).length == 1
  | _ => false

def rows (data : PreparedCompact) (req : ReqB) : Option (List (ChangeId × List Flag)) :=
  if fresh data req then some [] else LocalRefreshResolve.coldRows data.keys data.store.reads

@[noinline] def plan (data : PreparedCompact) (objects : Thunk ByteArray) (lb : ByteArray)
    (prov : Bool) (now : Nat) (req : ReqB) : Plan :=
  LocalRefreshResolveStream.fromPrepared data objects lb prov (rows data req) now req

theorem data_store {D : RdTables} {tm : Option Mmap} {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Written ob lb) (hT : TextIndexWritten D tm) :
    (LocalRefreshResolve.prepare D tm).store = clientStore D := by
  simp only [LocalRefreshResolve.prepare_eq hl I hD hT,LocalLand.fusedData_eq]
  change preparedCompact D tm = clientStore D
  rw [LocalLand.compactStore_eq hl I hD hT,clientStoreTexts_eq D tm hT]

theorem entry_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (rs : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) :
    LocalRefreshResolveStream.fromPrepared (LocalRefreshResolve.prepare D tm) objects lb prov rs now req =
      clientPlanTab none prov rs now req (clientSnap D objects lb) := by
  let data := LocalRefreshResolve.prepare D tm
  have hs : (⟨objects,.empty,lb,.ok data.store⟩ : RdMachine.SnapF) = clientSnap D objects lb := by
    rw [show data.store = clientStore D from data_store hl I hD hT]
    rfl
  have hc : data.keys.Valid data.store.reads := by
    simp only [data,LocalRefreshResolve.prepare_eq hl I hD hT]
    exact LocalLand.fused_keys_valid D tm
  rw [LocalRefreshResolveStream.fromPrepared_eq _ _ _ _ _ _ _ (loadedSnap objects lb)
    (by rw [hs]; exact clientSnap_rel hl I hD) (invSnap_loadedSnap hl I) hc]
  exact LocalRefreshResolve.preparedPlan_eq hl I hD hT prov rs now req

theorem fresh_entry_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (now : Nat) (ws : String) (j : Bool) (inp : InputB) (h : Nat)
    (hf : st.frontier = [h]) (hw : hasWorkspace st (wsId ws) = false) :
    LocalRefreshResolveStream.fromPrepared (LocalRefreshResolve.prepare D tm) objects lb prov (some [])
      now (.agent (.refresh ws j) inp) =
    LocalRefreshResolveStream.fromPrepared (LocalRefreshResolve.prepare D tm) objects lb prov none
      now (.agent (.refresh ws j) inp) := by
  rw [entry_eq hl I hD hT,entry_eq hl I hD hT,
    clientPlanTab_eq hl I hD none (tabIFor_none st),clientPlanTab_eq hl I hD none (tabIFor_none st)]
  unfold loadedPlan
  rw [RdMachine.mkOfGTU_nonland prov (some []) now _ _ rfl,
    RdMachine.mkOfGTU_nonland prov none now _ _ rfl,
    mkOfGT_refresh_nil_eq prov now ws j inp (loadedSnap objects lb) st h hl hf hw]

theorem none_reference_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    LocalRefreshResolveStream.fromPrepared (LocalRefreshResolve.prepare D tm) objects lb prov none now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  rw [entry_eq hl I hD hT,clientPlanTab_eq hl I hD none (tabIFor_none st),
    clientPlanTab_eq hl I hD none (tabIFor_none st)]
  exact LocalRefreshResolve.loadedPlan_policy_eq hF hR hl prov none hp
    (fun _ he => by cases he) now req hn

theorem plan_reference_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    plan (LocalRefreshResolve.prepare D tm) objects lb prov now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  let data := LocalRefreshResolve.prepare D tm
  have hd : data.store = clientStore D := data_store hl I hD hT
  have ha : data.store.reads.Agrees st := by rw [hd]; exact (clientStore_agrees hl I hD).reads
  have hc : data.keys.Valid data.store.reads := by
    simp only [data,LocalRefreshResolve.prepare_eq hl I hD hT]
    exact LocalLand.fused_keys_valid D tm
  unfold plan rows
  split
  · next hfresh =>
    cases req with
    | other r => cases hfresh
    | agent cmd inp =>
      cases cmd <;> try cases hfresh
      case refresh ws j =>
        have hh : (!hasWorkspaceCached data.keys data.store.reads (wsId ws)) = true ∧
            ((cachedFrontier data.keys data.store.reads).length == 1) = true := by
          simpa only [fresh,Bool.and_eq_true] using hfresh
        have hw : hasWorkspace st (wsId ws) = false := by
          simpa only [hasWorkspaceCached_eq data.keys hc ha,Bool.not_eq_true'] using hh.1
        have hf : (cachedFrontier data.keys data.store.reads).length = 1 := by
          exact beq_iff_eq.mp hh.2
        obtain ⟨h,he⟩ := List.length_eq_one_iff.mp hf
        have hfront : st.frontier = [h] := by
          simpa only [cachedFrontier_eq data.keys data.store.reads hc,readFrontier_eq ha] using he
        rw [fresh_entry_eq hl I hD hT prov now ws j inp h hfront hw]
        exact none_reference_eq hF hR hl I hD hT prov hp now _ rfl
  · exact LocalRefreshResolveStream.coldPreparedPlan_reference_eq hF hR hl I hD hT prov hp now req hn

#print axioms data_store
#print axioms entry_eq
#print axioms fresh_entry_eq
#print axioms none_reference_eq
#print axioms plan_reference_eq
end Mochi.Foot.LocalRefreshResolveRows
