import Mochi.Shell.LocalLandRead

namespace Mochi.Foot.LocalLand
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Disk

def depsWithKeys (get : Nat → Option CObj) (keys : KeyCache) (order : List Nat) :
    Std.HashMap Nat (List Nat) :=
  KeyEnv.buildMap (fun i => (readKeysCache get keys i).map (·.deps)) order

theorem depsWithKeys_eq (get : Nat → Option CObj) (sourceOrder order : List Nat) :
    depsWithKeys get (makeKeys get sourceOrder) order = depIndex get order := by
  unfold depsWithKeys depIndex
  rw [readKeysCache_eq]
  congr 1
  funext i
  change ((get i).map changeKeys).map (fun c => c.deps) = (get i).map (fun c => c.deps)
  cases get i <;> rfl

@[noinline] def fusedDataKeys (D : RdTables) (tm : Option Mmap) : PreparedCompact :=
  let get := changeAtMS D.objects D.index
  let tabs := fuseTabs get D.small.storeOrder.toList D.small.nextId
  let deps := depsWithKeys get tabs.keyCache tabs.op.order
  preparedRunDataWith D tm tabs.op tabs.anc deps tabs.keyCache tabs.cols

theorem fusedDataKeys_eq (D : RdTables) (tm : Option Mmap) :
    fusedDataKeys D tm = fusedData D tm := by
  simp only [fusedDataKeys,fusedData,fuseTabs_keys,depsWithKeys_eq]

@[csimp] theorem fusedData_eq_keys : @fusedData = @fusedDataKeys := by
  funext D tm
  exact (fusedDataKeys_eq D tm).symm

#print axioms depsWithKeys_eq
#print axioms fusedDataKeys_eq
#print axioms fusedData_eq_keys
end Mochi.Foot.LocalLand
