import MochiMmap.U64Loop
import MochiMmap.WordRef

namespace Mochi.Machine.Mmap

theorem shift8_or_byte_ofNat (x : BitVec 64) (b : UInt8) :
    ((x <<< 8) ||| b.toBitVec.setWidth 64) = BitVec.ofNat 64 (x.toNat*256+b.toNat) := by
  have he : ((x ++ b.toBitVec).setWidth 64) = ((x <<< 8) ||| b.toBitVec.setWidth 64) := by
    simp only [BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]
  rw [←he]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  rfl

/-- The register accumulator is the reference assembly reduced to 64 bits. -/
theorem wordBits_eq (byte : BitVec 64 → UInt8) (i n : Nat) (acc : BitVec 64) :
    wordBits byte i n acc = BitVec.ofNat 64
      (wordLoop (fun k => byte (BitVec.ofNat 64 k)) i n acc.toNat) := by
  induction n generalizing acc with
  | zero => simp [wordBits, wordLoop]
  | succ n ih =>
    rw [wordBits, ih, wordLoop, shift8_or_byte_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [wordLoop_eq, wordLoop_eq]
    simp [Nat.add_mod, Nat.mul_mod]

theorem wordLoop_congr {byte byte' : Nat → UInt8} (i n acc : Nat)
    (h : ∀ k, k < n → byte (i+k) = byte' (i+k)) :
    wordLoop byte i n acc = wordLoop byte' i n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [wordLoop, wordLoop, h n (by omega)]
    apply ih
    intro k hk
    exact h k (by omega)

/-- The eight machine iterations produce the existing little-endian read. -/
theorem wordBits_rdU64 (B : ByteArray) (i : Nat) (hsize : B.size < 2^63)
    (hin : i + 8 ≤ B.size) :
    wordBits (fun j => B[j.toNat]?.getD 0) i 8 0 =
      BitVec.ofNat 64 (Mochi.Disk.rdU64 B i) := by
  rw [wordBits_eq]
  change BitVec.ofNat 64 (wordLoop (fun k => B[(BitVec.ofNat 64 k).toNat]?.getD 0) i 8 0) = _
  have hb : wordLoop (fun k => B[(BitVec.ofNat 64 k).toNat]?.getD 0) i 8 0 =
      wordLoop (fun k => B[k]?.getD 0) i 8 0 := by
    apply wordLoop_congr
    intro k hk
    simp [Nat.mod_eq_of_lt (show i+k < 2^64 by omega)]
  rw [hb]
  have href := u64Ref_eq B i
  simpa [u64Ref, show ¬(B.size < 8 ∨ B.size - 8 < i) by omega] using
    congrArg (BitVec.ofNat 64) href

end Mochi.Machine.Mmap
