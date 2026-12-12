import MochiMmap.HeaderLayout
import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- A write within the fresh 24-byte header preserves the selected old bytes. -/
theorem header_write_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (pointer : BitVec 64) (offset size : Nat) (value : Int)
    (hfit : offset+size ≤ 24)
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ pointer+BitVec.ofNat 64 j) :
    ∀ p, owned p →
      (Mem.storeInt mem (pointer+BitVec.ofNat 64 offset) size value).get? p = mem.get? p := by
  intro p hp
  apply Mem.get?_storeInt_of_ne
  intro i hi
  have ha : pointer+BitVec.ofNat 64 offset+BitVec.ofNat 64 i =
      pointer+BitVec.ofNat 64 (offset+i) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [ha]
  exact hdisjoint p hp (offset+i) (by omega)

/-- The three header writes preserve the full selected frame. -/
theorem initialized_header_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (pointer : BitVec 64) (size : BitVec 64)
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ pointer+BitVec.ofNat 64 j) :
    let counted := Mem.storeInt mem pointer 4 1
    let tagged := Mem.storeInt counted (pointer+6#64) 2 0xf801
    let header := Mem.storeInt tagged (pointer+8#64) 16 (size ++ size).toInt
    ∀ p, owned p → header.get? p = mem.get? p := by
  dsimp only
  intro p hp
  have h0 := header_write_frame owned mem pointer 0 4 1 (by decide) hdisjoint p hp
  simp only [BitVec.add_zero] at h0
  have h6 := header_write_frame owned (Mem.storeInt mem pointer 4 1)
    pointer 6 2 0xf801 (by decide) hdisjoint p hp
  have h8 := header_write_frame owned
    (Mem.storeInt (Mem.storeInt mem pointer 4 1) (pointer+6#64) 2 0xf801)
    pointer 8 16 (size ++ size).toInt (by decide) hdisjoint p hp
  exact h8.trans (h6.trans h0)

end Mochi.Machine.Mmap
