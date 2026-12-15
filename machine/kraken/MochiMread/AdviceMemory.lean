import MochiMread.AdviceComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Complete native advice preserves every original ordinary byte outside the touched-counter word. -/
theorem put_slice_advice_memory_frame (data : MachineData) (base : Int64)
    (count : Nat) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : PutSliceAdviceComplete data base count world final)
    (address : BitVec 64)
    (outside : ∀ index, index<8 → address≠(base+2119552).toBitVec+BitVec.ofNat 64 index) :
    final.cpu.data.dmem.get? address=data.dmem.get? address := by
  have memory := completed.frame.frame.memory
  change final.cpu.data.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 0 at memory
  rw [memory]
  exact Mem.get?_storeInt_of_ne data.dmem (base+2119552).toBitVec address 8 0 outside

/-- The entire native code quote survives the actual counter reset. -/
theorem put_slice_advice_code_preserved (data : MachineData) (base : Int64)
    (count : Nat) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : PutSliceAdviceComplete data base count world final)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) :
    BytesAt final.cpu.data.dmem base.toBitVec readerPutSliceBytes := by
  intro index bounded
  have preserved := put_slice_advice_memory_frame data base count world final completed
    (base.toBitVec+BitVec.ofNat 64 index)
    (fun slot inside => put_slice_counter_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)
  exact preserved.trans (code index bounded)

/-- Any represented source disjoint from the counter retains its exact byte-array contents. -/
theorem put_slice_advice_bytes_preserved (data : MachineData) (base : Int64)
    (count : Nat) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : PutSliceAdviceComplete data base count world final)
    (address : BitVec 64) (bytes : ByteArray)
    (readable : BytesAt data.dmem address bytes.toList)
    (outside : ∀ index, index<bytes.size → ∀ slot, slot<8 →
      address+BitVec.ofNat 64 index≠(base+2119552).toBitVec+BitVec.ofNat 64 slot) :
    BytesAt final.cpu.data.dmem address bytes.toList := by
  intro index bounded
  have size : index<bytes.size := by
    simpa only [Mochi.Impl.BA.length_toList] using bounded
  exact (put_slice_advice_memory_frame data base count world final completed
    (address+BitVec.ofNat 64 index) (outside index size)).trans (readable index bounded)

end Mochi.Machine.Mread
