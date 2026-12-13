import MochiMmap.Machine

namespace Mochi.Machine.Mmap

/-- Distinct offsets below the address-space size stay distinct after relocation. -/
theorem code_offset_ne (base : Int64) (i n : Nat) (hi : i < n) (hn : n < 2^64) :
    base+.ofNat i ≠ base+.ofNat n := by
  intro heq
  have hb := congrArg Int64.toBitVec heq
  simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] at hb
  have hc := (BitVec.add_right_inj base.toBitVec).mp hb
  have hnat := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hi hn)] at hnat
  omega

end Mochi.Machine.Mmap
