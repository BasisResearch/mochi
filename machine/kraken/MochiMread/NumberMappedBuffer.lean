import MochiMread.NumberOutputMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- Both numeric stores retain the mapping of every buffer slot. -/
theorem put_number_buffer_mapped (mem : DataMem) (base : Int64) (length : UInt64) (byte : UInt8)
    (mapped : ∀ index, index < 65536 → ∃ old : UInt8,
      mem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some old) :
    ∀ index, index < 65536 → ∃ value : UInt8,
      (putCharMemory mem (base+272) length byte).get?
        ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some value := by
  intro index bounded
  rw [put_number_memory_eq]
  rw [Mem.get?_storeInt_of_ne _ _ _ 8 _ (by
    intro slot small
    exact (put_number_counter_disjoint base index slot bounded small).symm)]
  rw [Mem.get?_storeInt_one]
  split
  · exact ⟨_,rfl⟩
  · exact mapped index bounded

/-- A mapped buffer slot supplies the one-byte store admission. -/
theorem put_number_mapped_slot (mem : DataMem) (base : Int64) (length : UInt64)
    (shortBuffer : length.toNat < 65536)
    (mapped : ∀ index, index < 65536 → ∃ old : UInt8,
      mem.get? ((base+2121488).toBitVec+BitVec.ofNat 64 index)=some old) :
    ∃ old : Int, Mem.loadInt mem ((base+2121488).toBitVec+length.toBitVec) 1=some old := by
  obtain ⟨byte,readable⟩ := mapped length.toNat shortBuffer
  have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
  rw [bits,Mem.loadInt_one,readable]
  exact ⟨_,rfl⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_buffer_mapped
#print axioms Mochi.Machine.Mread.put_number_mapped_slot
