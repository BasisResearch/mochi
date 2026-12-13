import Mochi.Remote.RepairGate
import Mochi.Remote.ParallelPlan

namespace Mochi.Remote.RepairParallel
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- The generation indexes the entire pinned bundle, including its planner data. -/
def planner (old : Nat → (Nat × ReqB) → Plan) (snapshots : Nat → SnapT)
    (g : Nat) (x : Nat × ReqB) : Plan :=
  RepairGate.guardB x.2 (snapshots g) (old g x)

/-- A stale speculative success cannot carry its old coverage into commit. The
existing recheck gives the guarded serial planner on the current snapshot. -/
theorem rechecked_dirty_base (old : Nat → (Nat × ReqB) → Plan) (snapshots : Nat → SnapT)
    (current now : Nat) (req : ReqB)
    (candidate : ParallelPlan.Ticket (planner old snapshots) (now, req))
    (st : FState) (base : Base) (t : TreeK.TSnap) (b : Crash.Batch)
    (hr : TreeGate.checkedReqB req = true) (hb : RepairGate.baseReqB req = some base)
    (hs : (snapshots current).st = .ok st) (ht : RepairGate.baseTree st base = some t)
    (hv : (TreeK.flatten t).isSome = false)
    (ha : (ParallelPlan.recheck (planner old snapshots) current candidate).batch = some b) :
    RepairGate.Covers st base ∧ ∃ after,
      ((snapshots current).after (ParallelPlan.recheck (planner old snapshots) current candidate)).st = .ok after ∧
        TreeGate.valid after = true := by
  rw [ParallelPlan.recheck_eq] at ha ⊢
  exact RepairGate.guardB_accepted_dirty req (snapshots current) st base t
    (old current (now,req)) b hr hb hs ht hv ha

/-- Strengthening admission changes the serial policy, not the established
parallel-plan/serial-commit equivalence or the FIFO order. -/
theorem fifo_eq_serial (old : Nat → (Nat × ReqB) → Plan) (snapshots : Nat → SnapT)
    (advance : Nat → Plan → Nat)
    (candidates : List (Sigma fun req => ParallelPlan.Ticket (planner old snapshots) req))
    (initial : Nat × List Plan) :
    ParallelPlan.runFIFO (planner old snapshots) advance candidates initial =
      (candidates.map Sigma.fst).foldl (fun state req =>
        let value := planner old snapshots state.1 req
        (advance state.1 value, state.2 ++ [value])) initial :=
  ParallelPlan.runFIFO_eq_serial (planner old snapshots) advance candidates initial

#print axioms rechecked_dirty_base
#print axioms fifo_eq_serial
end Mochi.Remote.RepairParallel
