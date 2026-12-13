import Mochi.Foot.CachedRepair
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

structure OpIndex where
  entries : Std.HashMap Nat COp

/-- Build one change at a time. No store-wide intermediate list of ops is retained. -/
@[noinline] def makeOpIndex (get : Nat → Option CObj) (order : List Nat) : OpIndex :=
  ⟨order.foldl (fun m c => ((get c).toList.flatMap objOps).foldl (fun m co => m.insert co.id co) m) {}⟩

theorem makeOpIndex_eq (get : Nat → Option CObj) (order : List Nat) :
    (makeOpIndex get order).entries = opsIndex (order.flatMap fun c => (get c).toList.flatMap objOps) := by
  simp only [makeOpIndex,opsIndex,List.foldl_flatMap]

@[noinline] def indexedOp (back : Nat → Option COp) (index : OpIndex) (x : Nat) : Option COp :=
  index.entries[x]?.or (back x)

theorem indexedOp_eq (get : Nat → Option CObj) (order : List Nat) (back : Nat → Option COp)
    (H : ∀ co ∈ (order.flatMap fun c => (get c).toList.flatMap objOps), back co.id = some co) :
    indexedOp back (makeOpIndex get order) = back := by
  funext x
  simp only [indexedOp,makeOpIndex_eq]
  cases hc : (opsIndex (order.flatMap fun c => (get c).toList.flatMap objOps))[x]? with
  | none => rfl
  | some co => exact (opsIndex_sub back _ H x co hc).symm

#print axioms makeOpIndex_eq
#print axioms indexedOp_eq
end Mochi.Foot
