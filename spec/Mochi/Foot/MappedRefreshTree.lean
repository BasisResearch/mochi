import Mochi.Foot.MappedRefreshQueries
import Mochi.Foot.RefreshTreePlan

/-! The bounded query entry and the concurrent tree-advance entry preserve
exactly the same guarded refresh. Keep both implementations available. -/
namespace Mochi.Foot.MappedRefreshTree
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def reference (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  AttemptMemo.refresh req S fun U =>
    MappedRefreshQueries.guarded req U.rd (RefreshTree.plan tab cache prov rows now req U)

theorem reference_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    reference tab cache prov rows now req S =
      MappedRefreshQueries.reference tab cache prov rows now req S := by
  unfold reference MappedRefreshQueries.reference
  rw [AttemptMemo.refresh_eq,AttemptMemo.refresh_eq,
    RefreshTree.plan_eq tab cache prov rows now req S T h I hc ht]

theorem plan_eq (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    MappedRefreshQueries.plan tab cache prov rows now req S =
      reference tab cache prov rows now req S :=
  (MappedRefreshQueries.plan_eq tab cache prov rows now req S T h I hc ht).trans
    (reference_eq tab cache prov rows now req S T h I hc ht).symm

#print axioms reference_eq
#print axioms plan_eq
end Mochi.Foot.MappedRefreshTree
