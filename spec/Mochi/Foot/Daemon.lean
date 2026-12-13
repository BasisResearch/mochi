import Mochi.Foot.PlanRd
import Mochi.Remote.DaemonRd

namespace Mochi.Remote.RdMachine
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def planRd (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok D => Foot.planRd prov rows now D.reads req S.bytes S.l
  | .error e => daemonPlan prov rows now req ⟨S.bytes,S.l,.error e⟩

theorem planRd_sound (prov rows now req S S') (h : RelF2 S S') (I : InvSnap S') :
    planRd prov rows now req S = mkOfGT prov rows none none now req S' := by
  obtain ⟨ho, hot, hl, hst, hL⟩ := h
  rw [mkOfGT_eq]
  have hb : S.bytes = S'.bytes := by simp only [SnapF.bytes, SnapT.bytes, ho, hot]
  unfold planRd
  unfold StoreReadsFor at hst
  cases hr : S.rd with
  | ok D =>
    cases hs : S'.st with
    | ok st =>
      rw [hr, hs] at hst
      rw [hb, hl]
      dsimp only
      rw [Foot.planRd_eq (hL st hs) (I st hs) hst.reads]
      simp only [SnapT.ofT, hs]
      rfl
    | error e => rw [hr, hs] at hst; exact hst.elim
  | error e =>
    cases hs : S'.st with
    | ok st => rw [hr, hs] at hst; exact hst.elim
    | error e' =>
      rw [hr, hs] at hst
      simp only [SnapT.ofT, hs, hb, hl, hst]
      rfl

/-- A concrete machine: mapped reads at boot, P8's raw/per-key overlay after
commit, and the assembled request router. -/
def opsRd (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd) : FOps :=
  ⟨StoreRd.bootPinned objects log D, fun R b => R.after b.objs b.recs, planRd prov rows⟩

/-- The three machine obligations are discharged by the completed split.
A mapping certificate and the usual invariant are the boot premises. -/
theorem opsRd_sound (prov rows) {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) :
    FOk2 (opsRd prov rows objects log D) (mkOfGT prov rows none none) := by
  exact ⟨StoreRd.bootPinned_sound hl hD,
    fun R st ob lb b hl I hR => StoreRd.after_sound hl I hR b.objs b.recs,
    planRd_sound prov rows⟩

#print axioms planRd_sound
#print axioms opsRd_sound
end Mochi.Remote.RdMachine
