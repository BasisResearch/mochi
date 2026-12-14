import Mochi.Disk.RTab2Read

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread

theorem cell_position_no_wrap (index : UInt64)
    (guard : index.toNat ≤ (2^64-1-16)/8) :
    (index.toBitVec*8#64+16#64).toNat=16+8*index.toNat := by
  simp only [BitVec.toNat_add,BitVec.toNat_mul]
  simp [Nat.mul_comm,Nat.add_comm]
  omega

theorem cell_size_sub_no_wrap (size : UInt64) (long : 8 ≤ size.toNat) :
    (size.toBitVec-8#64).toNat=size.toNat-8 := by
  have limit : size.toNat < 2^64 := size.toBitVec.isLt
  simp only [BitVec.toNat_sub]
  change (18446744073709551608+size.toNat)%18446744073709551616=size.toNat-8
  rw [show 18446744073709551608+size.toNat=18446744073709551616+(size.toNat-8) by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem cell_part_forward_guard (size index : UInt64) (long : 8 ≤ size.toNat)
    (guard : index.toNat ≤ (2^64-1-16)/8) :
    (¬ (size.toBitVec-8#64).toNat < (index.toBitVec*8#64+16#64).toNat) ↔
      16+8*index.toNat+8 ≤ size.toNat := by
  rw [cell_size_sub_no_wrap size long,cell_position_no_wrap index guard]
  omega

theorem reader_cell_past_end (bytes : ByteArray) (index : Nat)
    (past : bytes.size < 16+8*index+8) :
    Mochi.Disk.R2.Read.cell bytes index=0 := by
  unfold Mochi.Disk.R2.Read.cell
  split
  · rfl
  · unfold Mochi.Disk.rdU64
    rw [ite_eq_right (by omega)]

theorem reader_cell_in_bounds (bytes : ByteArray) (index : Nat) (sizeBound : bytes.size < 2^64)
    (bounded : 16+8*index+8 ≤ bytes.size) :
    Mochi.Disk.R2.Read.cell bytes index=Mochi.Disk.rdU64 bytes (16+8*index) := by
  unfold Mochi.Disk.R2.Read.cell
  rw [ite_eq_right (by omega)]

end Mochi.Machine.Mread
