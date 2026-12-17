import Mochi.Foot.BoundedReadPlan
import Mochi.Remote.StatusBasis
import Mochi.Foot.MappedRefreshQueries
import Mochi.Foot.EverydayBasis

/-! The full agent status request can use the compact route's exact canonical
basis too. This identifies the complete plan, including its empty write batch,
with the mapped router it replaces. Invalid or conflicted bases retain that
router unchanged. -/
namespace Mochi.Foot.FullStatusBasis
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

 theorem plan_eq (tab : Option TabI) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now n : Nat)
    (basis : WorkspaceB) (j : Bool) (ws : String) (inp : InputB)
    (S : RdMachine.SnapF) (T : SnapT) (st : FState)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (H : ∀ s, T.st = .ok s → TabIFor s tab)
    (hs : T.st = .ok st) (hb : Base.parse inp.base.toList = some (.change n))
    (hm : st.mainSet.contains n = true)
    (hw : viewFilesBA (st.changeView n) = some basis) :
    StatusBasis.plan n basis j ws inp.files =
      RdMachine.planBoundedForge tab prov rows now (.agent (.status ws j) inp) S := by
  rw [RdMachine.planBoundedForge_eq,
    RdMachine.planReadsAllCached_eq tab prov rows now _ S T h I H,
    RdMachine.planKey_sound prov rows now _ S T h I]
  exact StatusBasis.full_plan_eq prov rows none none now n basis j ws inp T st hs hb hm hw

/-- Full agent requests are admitted as land-class protocol requests and use
`planFoot`, rather than the GET/read router. Cover that exact planner too. -/
theorem attempt_eq (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now n : Nat)
    (basis : WorkspaceB) (j : Bool) (ws : String) (inp : InputB)
    (S : RdMachine.SnapF) (T : SnapT) (st : FState)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (H : ∀ s, T.st = .ok s → TabIFor s tab)
    (hs : T.st = .ok st) (hb : Base.parse inp.base.toList = some (.change n))
    (hm : st.mainSet.contains n = true)
    (hw : viewFilesBA (st.changeView n) = some basis) :
    StatusBasis.plan n basis j ws inp.files =
      MappedRefreshQueries.plan tab cache prov rows now (.agent (.status ws j) inp) S := by
  have hg (p : Plan) : MappedRefreshQueries.guarded (.agent (.status ws j) inp) S.rd p = p := by
    cases hp : p.batch <;>
      simp [MappedRefreshQueries.guarded,ResolveSidesRd.addB,ResolveSidesRd.add,
        ResolveSeen.reads,ResolveAtomic.guardB,ResolveAtomic.guard,hp]
  rw [MappedRefreshQueries.plan_eq tab cache prov rows now _ S T h I hc H]
  simp only [MappedRefreshQueries.reference,AttemptMemo.refresh_eq,hg]
  rw [RefreshRetreat.plan_sound tab cache prov rows now _ S T h I hc H]
  change StatusBasis.plan n basis j ws inp.files =
    mkOfGTU prov rows none none now (.agent (.status ws j) inp) T
  rw [RdMachine.mkOfGTU_nonland prov rows now _ T rfl]
  exact StatusBasis.full_plan_eq prov rows none none now n basis j ws inp T st hs hb hm hw

#print axioms plan_eq
#print axioms attempt_eq

/-- Moving even saved-row bases into the read child preserves the previous
parent fallback's exact optional workspace; only the capped IO boundary moves. -/
theorem basis_packet_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (base : WorkspaceB) (saved : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (boot : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    BasisPacket.decodeRefs base (EverydayBasis.produce base saved tab boot cache R n ()) =
      some (SavedBasis.basis saved tab R n) := by
  rw [EverydayBasis.produce_eq hl I hR base saved tab boot cache hc n ()]
  rw [BasisPacket.produceRefs_readerAt_eq hl I hR boot cache hc]
  exact BasisPacket.produce_eq saved tab R n

/-- Diff basis replies keep the exact old historical workspace as well. -/
theorem diff_packet_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (base : WorkspaceB) (boot : Option Nat) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    BasisPacket.decodeRefs base
      (BasisPacket.produceAnyRefs base (BasisPacket.basisReaderAt boot cache R n) n ()) =
        some (some (RefreshRd.viewFilesAnyB R (some n))) := by
  rw [BasisPacket.produceAnyRefs_readerAt_eq hl I hR boot cache hc]
  exact BasisPacket.produceAny_eq R n

#print axioms basis_packet_eq
#print axioms diff_packet_eq
end Mochi.Foot.FullStatusBasis
