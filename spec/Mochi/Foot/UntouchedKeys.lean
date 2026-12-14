import Mochi.Foot.UntouchedPlan

/-! A side patch may require historical snapshots even for a current landing.
Keep the existing U planner, supplying the already proved compact key reader. -/
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def keyLandSnapshot (cache : KeyCache) (S : SnapF) : SnapF :=
  {S with rd := S.rd.map fun D => {D with reads := snapshotKeysReader cache D.reads}}

theorem keyLandSnapshot_eq (cache : KeyCache) (S : SnapF) (T : SnapT)
    (h : RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) : keyLandSnapshot cache S = S := by
  unfold keyLandSnapshot
  cases hr : S.rd with
  | error e => simp only [hr,Except.map]; cases S; simp_all
  | ok D =>
    obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
    cases hs : T.st with
    | error e => rw [hr,hs] at hreads; exact hreads.elim
    | ok st =>
      rw [hr,hs] at hreads
      simp only [hr,Except.map]
      rw [snapshotKeysReader_eq (hload st hs) (I st hs) hreads.reads cache (hc D hr)]
      cases S
      simp_all

def planTableLandKeysU (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB) (S : SnapF) : Plan :=
  planTableLandU tab cache prov rows now req
    (if isLand req then keyLandSnapshot cache S else S)

theorem planTableLandKeysU_nonland (tab cache prov rows now req S)
    (hn : isLand req = false) :
    planTableLandKeysU tab cache prov rows now req S = planTableLandU tab cache prov rows now req S := by
  simp only [planTableLandKeysU,hn,Bool.false_eq_true,if_false]

theorem planTableLandKeysU_eq (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planTableLandKeysU tab cache prov rows now req S = planTableLandU tab cache prov rows now req S := by
  rw [planTableLandKeysU,keyLandSnapshot_eq cache S T h I hc]
  simp only [ite_self]

theorem planTableLandKeysU_sound (tab cache prov rows now req S T)
    (h : RelF2 S T) (I : InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planTableLandKeysU tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planTableLandKeysU_eq tab cache prov rows now req S T h I hc]
  exact planTableLandU_sound tab cache prov rows now req S T h I hc ht

#print axioms keyLandSnapshot_eq
#print axioms planTableLandKeysU_sound
end Mochi.Remote.RdMachine
