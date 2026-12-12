import MochiMmap.SliceValue
import MochiMmap.Clamp

namespace Mochi.Machine.Mmap

/-- The full original slice is the existing opaque mapped model. -/
theorem slice_whole (m : Mochi.Disk.Mmap) : m.slice 0 m.model.size = m.model := by
  change m.model.extract 0 (0+m.model.size) = _
  simp only [Nat.zero_add,ByteArray.extract_zero_size]

/-- Every in-range natural has the exact scalar Lean argument word. -/
theorem NatArgument.scalar_input (n : Nat) (hn : n < 2^63) :
    NatArgument n (UInt64.ofNat (2*n+1)) := by
  simp only [NatArgument,hn,↓reduceIte,UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The compiled offset conversion recovers the complete in-range scalar. -/
theorem NatArgument.scalar_offset {n : Nat} {a : UInt64} (h : NatArgument n a) (hn : n < 2^63) :
    offsetWord a = UInt64.ofNat n := by
  obtain ⟨hodd,hvalue⟩ := h.scalar hn
  have hnot : ¬(a.toBitVec.take 32 &&& 1#32) = 0#32 := by rw [hodd]; decide
  simp only [offsetWord,hnot,↓reduceIte]
  apply UInt64.toNat_inj.mp
  have hu : (a >>> 1).toNat = n := hvalue
  simpa only [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show n < 2^64 by omega)] using hu

end Mochi.Machine.Mmap
