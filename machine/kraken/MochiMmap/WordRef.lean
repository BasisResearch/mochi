import MochiMmap.Spec
import Kraken.X64.Semantics

namespace Mochi.Machine.Mmap
open Mochi.Disk

/-- The word reader visits the highest byte first and shifts its accumulator. -/
def wordLoop (byte : Nat → UInt8) (i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => wordLoop byte i n (acc * 256 + (byte (i + n)).toNat)

def byteWindow (byte : Nat → UInt8) (i n : Nat) : List UInt8 :=
  (List.range n).map (fun k => byte (i + k))

theorem leNat_append (xs ys : List UInt8) :
    leNat (xs ++ ys) = leNat xs + leNat ys * 256 ^ xs.length := by
  induction xs with
  | nil => simp [leNat]
  | cons b bs ih =>
    simp [leNat, ih, Nat.pow_succ, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem wordLoop_eq (byte : Nat → UInt8) (i n acc : Nat) :
    wordLoop byte i n acc = acc * 256 ^ n + leNat (byteWindow byte i n) := by
  induction n generalizing acc with
  | zero => simp [wordLoop, byteWindow, leNat]
  | succ n ih =>
    rw [wordLoop, ih]
    simp [byteWindow, List.range_succ, leNat_append, leNat, Nat.pow_succ,
      Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem byteWindow_extract (B : ByteArray) (i n : Nat) (h : i + n ≤ B.size) :
    byteWindow (fun k => B[k]?.getD 0) i n = (B.extract i (i + n)).toList := by
  rw [Mochi.Impl.BA.toList_extract, Nat.add_sub_cancel_left]
  apply List.ext_getElem
  · simp [byteWindow]
    have hlen : B.toList.length = B.size := by simp [Mochi.Impl.BA.toList_eq]
    omega
  · intro k hk hk'
    have hkn : k < n := by simpa [byteWindow] using hk
    have hki : i + k < B.size := by omega
    simp [byteWindow, hki, Mochi.Impl.BA.getElem_toList]

/-- The C bounds check expressed with exact natural arithmetic. -/
def u64Ref (B : ByteArray) (i : Nat) : Nat :=
  if B.size < 8 ∨ B.size - 8 < i then 0 else
    wordLoop (fun k => B[k]?.getD 0) i 8 0

/-- The eight iterations compute the existing little-endian read. -/
theorem u64Ref_eq (B : ByteArray) (i : Nat) : u64Ref B i = rdU64 B i := by
  unfold u64Ref rdU64
  split <;> rename_i h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), wordLoop_eq, byteWindow_extract B i 8 (by omega)]
    simp

/-- Every in-bounds word fits an unsigned 64-bit register. -/
theorem wordLoop_eight_bound (B : ByteArray) (i : Nat) :
    wordLoop (fun k => B[k]?.getD 0) i 8 0 < 2^64 := by
  rw [wordLoop_eq]
  simp only [Nat.zero_mul, Nat.zero_add]
  have h := leNat_lt (byteWindow (fun k => B[k]?.getD 0) i 8)
  simpa [byteWindow] using h

/-- One machine shift-and-OR step is exact while the accumulator has at most
seven bytes. -/
theorem shift8_or_byte (x : BitVec 64) (b : UInt8) (hx : x.toNat < 2^56) :
    ((x <<< 8) ||| b.toBitVec.setWidth 64).toNat = x.toNat * 256 + b.toNat := by
  have hshift : x.toNat * 256 < 2^64 := by omega
  have hbyte : b.toNat < 2^64 := Nat.lt_trans b.toNat_lt (by decide)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  simp only [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshift, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hbyte]
  simpa [Nat.shiftLeft_eq] using
    (Nat.shiftLeft_add_eq_or_of_lt (i := 8) b.toNat_lt x.toNat).symm

end Mochi.Machine.Mmap
