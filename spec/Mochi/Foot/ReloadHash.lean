import Mochi.Foot.Reads
import Mochi.Remote.PlanT
import Mochi.Impl.Fast.ReplayHash

/-! The byte-store compatibility branch uses the exact indexed loader and
the loaded daemon's thunked planner. Register the equality before compiling
the refresh consumer; the earlier Reads module retains its original definition. -/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- The original reload, with hash-indexed replay and lazy planner byte reads. -/
@[noinline] def reloadPlanHash (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapB) : Plan :=
  mkOfGT prov rows none none now req
    ⟨Thunk.pure S.o, ByteArray.empty, S.l, FState.loadHash S.o S.l⟩

/-- All plans, including errors and tableless compatibility cases, are retained. -/
theorem reloadPlanHash_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (req : ReqB) (S : SnapB) :
    reloadPlanHash prov rows now req S = reloadPlan prov rows now req S := by
  simp only [reloadPlanHash, mkOfGT_eq, SnapT.ofT, SnapT.bytes,
    ba_append_empty, FState.loadHash_eq, FState.loadLinear_eq]
  rfl

@[csimp] theorem reloadPlan_eq_hash : @reloadPlan = @reloadPlanHash := by
  funext prov rows now req S
  exact (reloadPlanHash_eq prov rows now req S).symm

#print axioms reloadPlanHash_eq
#print axioms reloadPlan_eq_hash
end Mochi.Foot
