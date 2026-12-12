import MochiMmap.U8Spec

namespace Mochi.Machine.Mmap

/-- The shim's scalar offset conversion, with a large Nat mapped past the end. -/
def offsetWord (a : UInt64) : UInt64 :=
  if (a.toBitVec.take 32 &&& 1#32) = 0#32 then -1 else a >>> 1

def minWord (a b : UInt64) : UInt64 := if a.toNat ≤ b.toNat then a else b

def clampWords (size i n : UInt64) : UInt64 × UInt64 :=
  let start := minWord size (offsetWord i)
  (start, minWord (size-start) (offsetWord n))

theorem minWord_toNat (a b : UInt64) : (minWord a b).toNat = min a.toNat b.toNat := by
  unfold minWord
  split <;> rename_i h
  · exact (Nat.min_eq_left h).symm
  · exact (Nat.min_eq_right (by omega)).symm

theorem offsetWord_min_eq (n : Nat) (a : UInt64) (ha : NatArgument n a)
    (bound : Nat) (hb : bound < 2^63) :
    min (offsetWord a).toNat bound = min n bound := by
  by_cases hn : n < 2^63
  · obtain ⟨hodd, hvalue⟩ := ha.scalar hn
    have hnot : ¬ (a.toBitVec.take 32 &&& 1#32) = 0#32 := by
      rw [hodd]
      decide
    simp only [offsetWord, hnot, ↓reduceIte]
    have hu : (a >>> 1).toNat = n := hvalue
    rw [hu]
  · have he := ha.even (by omega)
    simp only [offsetWord, he, ↓reduceIte]
    rw [Nat.min_eq_right (by change bound ≤ 18446744073709551615; omega),
      Nat.min_eq_right (by omega)]

theorem clampWords_toNat (size a b : UInt64) (i n : Nat)
    (hs : size.toNat < 2^63) (hi : NatArgument i a) (hn : NatArgument n b) :
    (clampWords size a b).1.toNat = min i size.toNat ∧
    (clampWords size a b).2.toNat = min n (size.toNat - min i size.toNat) := by
  have hstart : (minWord size (offsetWord a)).toNat = min i size.toNat := by
    rw [minWord_toNat, Nat.min_comm, offsetWord_min_eq i a hi size.toNat hs]
  have hle : minWord size (offsetWord a) ≤ size := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [minWord_toNat]
    exact Nat.min_le_left _ _
  have hrest : (size - minWord size (offsetWord a)).toNat = size.toNat - min i size.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hle, hstart]
  constructor
  · exact hstart
  · change (minWord (size-minWord size (offsetWord a)) (offsetWord b)).toNat = _
    rw [minWord_toNat, Nat.min_comm,
      offsetWord_min_eq n b hn _ (by rw [hrest]; omega), hrest]

/-- The machine-word clamp selects exactly the existing ByteArray.extract body. -/
theorem clamp_slice_eq (B : ByteArray) (i n : Nat) (a b : UInt64)
    (hs : B.size < 2^63) (hi : NatArgument i a) (hn : NatArgument n b) :
    B.extract (clampWords B.size.toUInt64 a b).1.toNat
      ((clampWords B.size.toUInt64 a b).1.toNat + (clampWords B.size.toUInt64 a b).2.toNat) =
      B.extract i (i+n) := by
  have hsize : B.size.toUInt64.toNat = B.size := by
    simp [Nat.toUInt64, Nat.mod_eq_of_lt (show B.size < 2^64 by omega)]
  have h := clampWords_toNat B.size.toUInt64 a b i n (by simpa only [hsize] using hs) hi hn
  rw [hsize] at h
  rw [h.1, h.2]
  exact Mochi.Disk.sliceRef_eq B i n

end Mochi.Machine.Mmap
