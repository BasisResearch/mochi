import MochiMmap.HeaderMeta

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Disjoint offset ranges retain their complete loads across a store. -/
theorem load_store_offsets_disjoint (mem : DataMem) (base : BitVec 64)
    (writeOffset readOffset writeSize readSize : Nat) (value : Int)
    (hw : writeOffset+writeSize ≤ 2^64) (hr : readOffset+readSize ≤ 2^64)
    (hgap : writeOffset+writeSize ≤ readOffset ∨ readOffset+readSize ≤ writeOffset) :
    Mem.loadInt (Mem.storeInt mem (base+BitVec.ofNat 64 writeOffset) writeSize value)
      (base+BitVec.ofNat 64 readOffset) readSize =
      Mem.loadInt mem (base+BitVec.ofNat 64 readOffset) readSize := by
  apply Mem.loadInt_congr
  intro i hi
  apply Mem.get?_storeInt_of_ne
  intro j hj
  have ha : base+BitVec.ofNat 64 readOffset+BitVec.ofNat 64 i = base+BitVec.ofNat 64 (readOffset+i) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  have hb : base+BitVec.ofNat 64 writeOffset+BitVec.ofNat 64 j = base+BitVec.ofNat 64 (writeOffset+j) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [ha,hb]
  exact offset_address_ne base (readOffset+i) (writeOffset+j) (by omega) (by omega) (by omega)

/-- The stored header has reference count one, byte-sized elements, and
the exact size and capacity required by the scalar-array ABI. -/
theorem initialized_header_layout (mem : DataMem) (pointer : UInt64) (size : BitVec 64)
    (B : ByteArray) (hsize : B.size = size.toNat) :
    let counted := Mem.storeInt mem pointer.toBitVec 4 1
    let tagged := Mem.storeInt counted (pointer.toBitVec+6#64) 2 0xf801
    let header := Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt
    ByteArrayMeta header pointer B ∧
      Mem.loadInt header pointer.toBitVec 4 = some 1 ∧
      Mem.loadInt header (pointer.toBitVec+6#64) 1 = some 1 ∧
      Mem.loadInt header (pointer.toBitVec+16#64) 8 = some B.size := by
  let counted := Mem.storeInt mem pointer.toBitVec 4 1
  let tagged := Mem.storeInt counted (pointer.toBitVec+6#64) 2 0xf801
  let header := Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt
  change ByteArrayMeta header pointer B ∧ _
  refine ⟨initialized_header_meta mem pointer size B hsize,?_,?_,?_⟩
  · have h1 := load_store_offsets_disjoint tagged pointer.toBitVec 8 0 16 4 (size ++ size).toInt
      (by decide) (by decide) (by decide)
    have h2 := load_store_offsets_disjoint counted pointer.toBitVec 6 0 2 4 0xf801
      (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h1 h2
    change Mem.loadInt (Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt) pointer.toBitVec 4 = _
    rw [h1]
    change Mem.loadInt (Mem.storeInt counted (pointer.toBitVec+6#64) 2 0xf801) pointer.toBitVec 4 = _
    rw [h2,Mem.loadInt_storeInt mem pointer.toBitVec 4 1 (by decide)]
    decide
  · have h1 := load_store_offsets_disjoint tagged pointer.toBitVec 8 6 16 1 (size ++ size).toInt
      (by decide) (by decide) (by decide)
    change Mem.loadInt (Mem.storeInt tagged (pointer.toBitVec+8#64) 16 (size ++ size).toInt) (pointer.toBitVec+6#64) 1 = _
    rw [h1]
    have hb := stored_byte counted (pointer.toBitVec+6#64) 2 0 0xf801 (by decide) (by decide)
    simp only [BitVec.add_zero] at hb
    have hb' : tagged[pointer.toBitVec+6#64]? = some 1 := by
      simpa only [tagged,Std.ExtHashMap.get?_eq_getElem?,show (Int.toBytes 2 0xf801)[0]? = some 1 by decide] using hb
    simp [Mem.loadInt,Mem.loadBytes,List.allSome,Int.ofBytes,hb']
  · rw [hsize]
    have hcap := duplicate_store_capacity tagged (pointer.toBitVec+8#64) size
    have ha : pointer.toBitVec+8#64+8#64 = pointer.toBitVec+16#64 := by
      rw [BitVec.add_assoc]
      rfl
    simpa only [header,ha] using hcap

end Mochi.Machine.Mmap
