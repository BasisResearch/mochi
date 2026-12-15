import MochiMread.PutSliceBufferedFullSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The remaining physical buffer capacity is represented exactly at native width. -/
theorem put_slice_capacity_nat (pending : UInt64) (short : pending.toNat<65536) :
    (UInt64.ofNat (65536-pending.toNat)).toNat=65536-pending.toNat := by
  apply UInt64.toNat_ofNat_of_lt'
  change 65536-pending.toNat<2^64
  omega

/-- Filling the available capacity produces exactly the full native buffer count. -/
theorem put_slice_filled_count (pending : UInt64) (short : pending.toNat<65536) :
    UInt64.ofNat (65536-pending.toNat)+pending=65536 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,put_slice_capacity_nat pending short,show (65536 : UInt64).toNat=65536 by rfl]
  omega

/-- A chunk that fills the buffer leaves exactly the positive uncopied suffix without word wrap. -/
theorem put_slice_filling_remainder (pending length : UInt64) (short : pending.toNat<65536)
    (overflow : 65536-pending.toNat<length.toNat) :
    (length-UInt64.ofNat (65536-pending.toNat)).toNat=length.toNat-(65536-pending.toNat) ∧
      0<(length-UInt64.ofNat (65536-pending.toNat)).toNat := by
  have capacity := put_slice_capacity_nat pending short
  have bounded : UInt64.ofNat (65536-pending.toNat)≤length := by
    rw [UInt64.le_iff_toNat_le,capacity]
    omega
  rw [UInt64.toNat_sub_of_le _ _ bounded,capacity]
  exact ⟨rfl,by omega⟩

end Mochi.Machine.Mread
