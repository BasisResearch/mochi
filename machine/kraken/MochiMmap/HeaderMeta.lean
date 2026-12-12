import MochiMmap.HeaderWords
import MochiMmap.ByteArrayABI

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem offset_address_ne (base : BitVec 64) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hne : a ≠ b) : base+BitVec.ofNat 64 a ≠ base+BitVec.ofNat 64 b := by
  intro h
  have he := congrArg (fun x : BitVec 64 => (x-base).toNat) h
  simp only [BitVec.add_comm base,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he
  exact hne he

/-- The reference-count, tag and paired-word stores build the existing
Lean byte-array metadata representation. -/
theorem initialized_header_meta (mem : DataMem) (pointer : UInt64) (size : BitVec 64)
    (B : ByteArray) (hsize : B.size = size.toNat) :
    let counted := Mem.storeInt mem pointer.toBitVec 4 1
    let tagged := Mem.storeInt counted (pointer.toBitVec+6#64) 2 0xf801
    let header := Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt
    ByteArrayMeta header pointer B := by
  let counted := Mem.storeInt mem pointer.toBitVec 4 1
  let tagged := Mem.storeInt counted (pointer.toBitVec+6#64) 2 0xf801
  let header := Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt
  change ByteArrayMeta header pointer B
  have htagByte : tagged.get? (pointer.toBitVec+7#64) = some 248 := by
    have h := stored_byte counted (pointer.toBitVec+6#64) 2 1 0xf801 (by decide) (by decide)
    have ha : pointer.toBitVec+6#64+BitVec.ofNat 64 1 = pointer.toBitVec+7#64 := by
      rw [BitVec.add_assoc]
      rfl
    rw [ha] at h
    simpa only [tagged,show (Int.toBytes 2 0xf801)[1]? = some 248 by decide] using h
  have htagRead : Mem.loadInt tagged (pointer.toBitVec+7#64) 1 = some 248 := by
    have hb : tagged[pointer.toBitVec+7#64]? = some 248 := by
      simpa only [Std.ExtHashMap.get?_eq_getElem?] using htagByte
    simp [Mem.loadInt,Mem.loadBytes,List.allSome,Int.ofBytes,hb]
  have htagFrame : Mem.loadInt header (pointer.toBitVec+7#64) 1 =
      Mem.loadInt tagged (pointer.toBitVec+7#64) 1 := by
    apply Mem.loadInt_congr
    intro i hi
    have hz : i = 0 := by omega
    subst i
    simp only [BitVec.add_zero]
    apply Mem.get?_storeInt_of_ne
    intro j hj
    have ha : pointer.toBitVec+8#64+BitVec.ofNat 64 j = pointer.toBitVec+BitVec.ofNat 64 (8+j) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    rw [ha]
    exact offset_address_ne pointer.toBitVec 7 (8+j) (by decide) (by omega) (by omega)
  refine ⟨?_,htagFrame.trans htagRead,?_⟩
  · rw [hsize]
    exact size.isLt
  · rw [hsize]
    exact duplicate_store_size tagged (pointer.toBitVec+8#64) size

end Mochi.Machine.Mmap
