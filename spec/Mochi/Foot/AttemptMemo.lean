import Mochi.Foot.ResolveRoots

set_option autoImplicit false

/-! One request-local reader shared by the complete bounded refresh attempt.
The memoized reader is equal for arbitrary inputs; no cache certificate or
loaded-state assumption is added. -/
namespace Mochi.Foot.AttemptMemo
open Mochi Mochi.Impl Mochi.Impl.Fast

@[noinline] def reader (R : Rd) : Rd :=
  memoHeads (ResolveRoots.memoRoot {} R)

theorem reader_eq (R : Rd) : reader R = R := by
  rw [reader,memoHeads_eq,ResolveRoots.memoRoot_eq]

def store (D : StoreRd) : StoreRd := {D with reads := reader D.reads}

theorem store_eq (D : StoreRd) : store D = D := by
  unfold store
  rw [reader_eq]

def snapshot (S : Mochi.Remote.RdMachine.SnapF) : Mochi.Remote.RdMachine.SnapF :=
  {S with rd := S.rd.map store}

theorem snapshot_eq (S : Mochi.Remote.RdMachine.SnapF) : snapshot S = S := by
  have he : S.rd.map store = S.rd := by
    cases S.rd <;> simp only [Except.map,store_eq]
  calc
    snapshot S = {S with rd := S.rd} := by unfold snapshot; rw [he]
    _ = S := by cases S; rfl

@[noinline] def withSnapshot (S : Mochi.Remote.RdMachine.SnapF)
    (f : Mochi.Remote.RdMachine.SnapF → Mochi.Remote.Plan) : Mochi.Remote.Plan :=
  f (snapshot S)

theorem withSnapshot_eq (S : Mochi.Remote.RdMachine.SnapF)
    (f : Mochi.Remote.RdMachine.SnapF → Mochi.Remote.Plan) : withSnapshot S f = f S := by
  rw [withSnapshot,snapshot_eq]

@[noinline] def refresh (req : Mochi.Remote.ReqB) (S : Mochi.Remote.RdMachine.SnapF)
    (f : Mochi.Remote.RdMachine.SnapF → Mochi.Remote.Plan) : Mochi.Remote.Plan :=
  match req with
  | .agent (.refresh ..) _ => withSnapshot S f
  | _ => f S

theorem refresh_eq (req : Mochi.Remote.ReqB) (S : Mochi.Remote.RdMachine.SnapF)
    (f : Mochi.Remote.RdMachine.SnapF → Mochi.Remote.Plan) : refresh req S f = f S := by
  cases req with
  | other r => rfl
  | agent cmd inp => cases cmd <;> simp only [refresh,withSnapshot_eq]

#print axioms reader_eq
#print axioms store_eq
#print axioms snapshot_eq
#print axioms withSnapshot_eq
#print axioms refresh_eq
end Mochi.Foot.AttemptMemo
