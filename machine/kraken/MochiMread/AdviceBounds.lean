import MochiMread.AdviceInvariant

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A bounded table count has its exact native 64-bit representation. -/
theorem put_slice_advice_count_nat (count : Nat) (bounded : count≤24) :
    (UInt64.ofNat count).toNat=count := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual native index increment cannot wrap before the final represented descriptor. -/
theorem put_slice_advice_index_next (data : MachineData) (count index : Nat)
    (bounded : count≤24) (live : index<count) (cursor : data.regs.r10.toNat=index) :
    (data.regs.r10+1).toNat=index+1 := by
  rw [UInt64.toNat_add,cursor]
  change (index+1)%2^64=index+1
  exact Nat.mod_eq_of_lt (by omega)

/-- The mapped-table readability invariant transports through byte-preserving advice instructions. -/
theorem PutSliceAdviceMaps.frame (data current : MachineData) (base : Int64) (count : Nat)
    (maps : PutSliceAdviceMaps data.dmem base count) (memory : current.dmem=data.dmem) :
    PutSliceAdviceMaps current.dmem base count := by
  rw [memory]
  exact maps

end Mochi.Machine.Mread
