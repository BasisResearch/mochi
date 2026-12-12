import MochiMmap.StoreByte
import MochiMmap.HeaderLayout

namespace Mochi.Machine.Mmap

theorem payload_address_offset (pointer : BitVec 64) (index : Nat) :
    pointer+BitVec.ofNat 64 index+24#64 = pointer+BitVec.ofNat 64 (index+24) := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem payload_address_ne (pointer : BitVec 64) (i j : Nat)
    (hi : i+24 < 2^64) (hj : j+24 < 2^64) (hne : i ≠ j) :
    pointer+BitVec.ofNat 64 i+24#64 ≠ pointer+BitVec.ofNat 64 j+24#64 := by
  rw [payload_address_offset,payload_address_offset]
  exact offset_address_ne pointer (i+24) (j+24) hi hj (by omega)

/-- A byte store preserves a different one-byte load. -/
theorem load_store_byte_other (mem : DataMem) (read write : BitVec 64) (value : Int)
    (hne : read ≠ write) :
    Mem.loadInt (Mem.storeInt mem write 1 value) read 1 = Mem.loadInt mem read 1 := by
  apply Mem.loadInt_congr
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp only [BitVec.add_zero]
  apply Mem.get?_storeInt_of_ne
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  simpa only [BitVec.add_zero] using hne

end Mochi.Machine.Mmap
