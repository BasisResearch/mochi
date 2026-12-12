import MochiMmap.SliceCopyMemory

namespace Mochi.Machine.Mmap

/-- The three header writes leave every in-range payload byte readable with
its original value, including the bytes provided by the raw allocator. -/
theorem initialized_header_payload (mem : DataMem) (pointer : BitVec 64)
    (size : BitVec 64) (index : Nat) (hi : index+25 ≤ 2^64) :
    let counted := Mem.storeInt mem pointer 4 1
    let tagged := Mem.storeInt counted (pointer+6#64) 2 0xf801
    let header := Mem.storeInt tagged (pointer+8#64) 16 (size ++ size).toInt
    Mem.loadInt header (pointer+BitVec.ofNat 64 index+24#64) 1 =
      Mem.loadInt mem (pointer+BitVec.ofNat 64 index+24#64) 1 := by
  dsimp only
  rw [payload_address_offset]
  have h8 := load_store_offsets_disjoint
    (Mem.storeInt (Mem.storeInt mem pointer 4 1) (pointer+6#64) 2 0xf801)
    pointer 8 (index+24) 16 1 (size ++ size).toInt (by decide) (by omega) (by omega)
  have h6 := load_store_offsets_disjoint (Mem.storeInt mem pointer 4 1)
    pointer 6 (index+24) 2 1 0xf801 (by decide) (by omega) (by omega)
  have h0 := load_store_offsets_disjoint mem pointer 0 (index+24) 4 1 1 (by decide) (by omega) (by omega)
  simp only [BitVec.add_zero] at h0
  rw [h8,h6,h0]

/-- Initialization preserves the allocator-owned size-class header word. -/
theorem initialized_header_runtime_meta (mem : DataMem) (pointer : BitVec 64) (size : BitVec 64) :
    let counted := Mem.storeInt mem pointer 4 1
    let tagged := Mem.storeInt counted (pointer+6#64) 2 0xf801
    let header := Mem.storeInt tagged (pointer+8#64) 16 (size ++ size).toInt
    Mem.loadInt header (pointer+4#64) 2 = Mem.loadInt mem (pointer+4#64) 2 := by
  dsimp only
  have h8 := load_store_offsets_disjoint
    (Mem.storeInt (Mem.storeInt mem pointer 4 1) (pointer+6#64) 2 0xf801)
    pointer 8 4 16 2 (size ++ size).toInt (by decide) (by decide) (by decide)
  have h6 := load_store_offsets_disjoint (Mem.storeInt mem pointer 4 1)
    pointer 6 4 2 2 0xf801 (by decide) (by decide) (by decide)
  have h0 := load_store_offsets_disjoint mem pointer 0 4 4 2 1 (by decide) (by decide) (by decide)
  simp only [BitVec.add_zero] at h0
  rw [h8,h6,h0]

end Mochi.Machine.Mmap
