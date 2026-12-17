import Mochi.Foot.LocalRefreshResolve
import Mochi.Foot.RefreshByteViews
import Mochi.Foot.LocalResolveKeys

/-! Preserve the request's prepared head and historical roots throughout a
local refresh/resolve, rather than installing another historical replay reader. -/
namespace Mochi.Foot.LocalRefreshResolveStream
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

@[noinline] def attempt (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) (D : StoreRd) (inp : InputB) : Plan :=
  let E := refreshReadStore D inp
  let p := LocalResolveKeys.plan cache prov rows now E.reads req ⟨S.bytes,S.l,.ok default⟩
  if admitRd E (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
  else LocalLand.inner none cache prov rows now req S

theorem attempt_eq (cache prov rows now req S T D inp)
    (h : RdMachine.RelF2 S T) (I : InvSnap T) (hD : S.rd = .ok D)
    (hc : ∀ A, S.rd = .ok A → cache.Valid A.reads) (hn : isLand req = false) :
    attempt cache prov rows now req S D inp = LocalLand.inner none cache prov rows now req S := by
  have hd := h.2.2.2.1
  cases hs : T.st with
  | error e => rw [hD,hs] at hd; exact hd.elim
  | ok st =>
    rw [hD,hs] at hd
    have hb : S.bytes = T.bytes := by simp only [RdMachine.SnapF.bytes,SnapT.bytes,h.1,h.2.1]
    have hl : FState.loadB S.bytes S.l = .ok st := by
      rw [hb,h.2.2.1]
      exact h.2.2.2.2 st hs
    have he : refreshReadStore D inp = D := refreshReadStore_eq (I st hs) hd inp
    have hp : planRRFCached cache replyF prov rows now D.reads req ⟨S.bytes,S.l,.ok default⟩ =
        daemonPlan prov rows now req ⟨T.bytes,T.l,T.st⟩ := by
      rw [planRRFCached_eq cache _ _ _ _ _ _ _ (hc D hD),
        planRRF_eq replyF hl (I st hs) hd.reads]
      simp only [hs,hb,h.2.2.1]
    have hold : LocalLand.inner none cache prov rows now req S =
        RepairGate.guardB req T (daemonPlan prov rows now req ⟨T.bytes,T.l,T.st⟩) := by
      rw [LocalLand.inner_eq none cache prov rows now req S T h I hc
          (fun s _ => tabIFor_none s),
        UFlatRetry.plan_sound none cache prov rows now req S T h I hc (fun s _ => tabIFor_none s),
        RdMachine.mkOfGTU_nonland prov rows now req T hn,mkOfGT_eq]
      rfl
    unfold attempt
    rw [he]
    dsimp only
    rw [LocalResolveKeys.plan_eq cache D.reads (hc D hD),RefreshByteViews.plan_eq]
    split
    · next ha =>
      have had := admitRd_sound hl (I st hs) hd _ _ _ ha
      rw [hold,← hp]
      change _ = RepairGate.guard _ _ T.st _
      rw [hs]
      exact had.symm
    · rfl

@[noinline] def inner (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match S.rd,req with
  | .ok D,.agent (.refresh ..) inp | .ok D,.agent (.resolve ..) inp =>
    attempt cache prov rows now req S D inp
  | _,_ => LocalLand.inner none cache prov rows now req S

theorem inner_eq (cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    inner cache prov rows now req S = LocalLand.inner none cache prov rows now req S := by
  cases hd : S.rd with
  | error e => cases req <;> simp only [inner,hd]
  | ok D =>
    cases req with
    | other r => simp only [inner,hd]
    | agent cmd inp =>
      cases cmd <;> simp only [inner,hd]
      all_goals exact attempt_eq cache prov rows now _ S T D inp h I hd hc rfl

@[noinline] def fromPrepared (data : PreparedCompact) (objects : Thunk ByteArray)
    (lb : ByteArray) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) : Plan :=
  let S : RdMachine.SnapF := ⟨objects,.empty,lb,.ok data.store⟩
  ResolveSidesRd.addB req S.rd
    (ResolveSeen.reads req S.rd
      (ResolveAtomic.guardB req (inner data.keys prov rows now req S)))

theorem fromPrepared_eq (data : PreparedCompact) (objects : Thunk ByteArray)
    (lb : ByteArray) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (T : SnapT)
    (h : RdMachine.RelF2 ⟨objects,.empty,lb,.ok data.store⟩ T) (I : InvSnap T)
    (hc : data.keys.Valid data.store.reads) :
    fromPrepared data objects lb prov rows now req =
      LocalRefreshResolve.fromPrepared data objects lb prov rows now req := by
  simp only [fromPrepared,LocalRefreshResolve.fromPrepared,LocalLand.plan]
  rw [inner_eq data.keys prov rows now req _ T h I]
  intro D he
  cases he
  exact hc

/-- The actual prepared cold entry retains the complete old plan. -/
theorem coldPreparedPlan_reference_eq (hF : NoCollisionF) (hR : NoCollisionR)
    {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray} {lb : ByteArray}
    {st : FState} (hl : FState.loadB objects.get lb = .ok st) (I : st.Inv)
    (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (prov : Bool) (hp : prov = true → ∃ rd, Twin ⟨objects.get.toList, lb.toList⟩ rd)
    (now : Nat) (req : ReqB) (hn : isLand req = false) :
    fromPrepared (LocalRefreshResolve.prepare D tm) objects lb prov
      (LocalRefreshResolve.coldRows (LocalRefreshResolve.prepare D tm).keys
        (LocalRefreshResolve.prepare D tm).store.reads) now req =
      clientPlanTab none false none now req (clientSnap D objects lb) := by
  let data := LocalRefreshResolve.prepare D tm
  have he : data.store = (clientStore D) := by
    simp only [data,LocalRefreshResolve.prepare_eq hl I hD hT,LocalLand.fusedData_eq]
    change preparedCompact D tm = clientStore D
    rw [LocalLand.compactStore_eq hl I hD hT,clientStoreTexts_eq D tm hT]
  have hs : (⟨objects,.empty,lb,.ok data.store⟩ : RdMachine.SnapF) = clientSnap D objects lb := by
    rw [he]
    rfl
  have hc : data.keys.Valid data.store.reads := by
    simp only [data,LocalRefreshResolve.prepare_eq hl I hD hT]
    exact LocalLand.fused_keys_valid D tm
  rw [fromPrepared_eq _ _ _ _ _ _ _ (loadedSnap objects lb)
    (by rw [hs]; exact clientSnap_rel hl I hD) (invSnap_loadedSnap hl I) hc]
  exact LocalRefreshResolve.coldPreparedPlan_reference_eq hF hR hl I hD hT prov hp now req hn

#print axioms coldPreparedPlan_reference_eq

#print axioms attempt_eq
#print axioms inner_eq
#print axioms fromPrepared_eq
end Mochi.Foot.LocalRefreshResolveStream
