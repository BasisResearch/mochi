import MochiMread.AdviceDispatchComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Original owned bytes survive both native tick branches and the entire advice loop. -/
theorem PutSliceDispatchComplete.original_frame {data base counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (owned : BitVec 64 → Prop)
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (counterSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2119552).toBitVec+BitVec.ofNat 64 index) :
    ∀ address, owned address → final.cpu.data.dmem.get? address=data.dmem.get? address := by
  intro address member
  rw [completed.memory]
  exact (Mem.get?_storeInt_of_ne (putSlicePrologueData data).dmem (base+2119552).toBitVec
    address 8 _ (counterSeparate address member)).trans
    (put_slice_prologue_frame owned data separate address member)

/-- All four original saved words survive advice and the optional counter reset. -/
theorem PutSliceDispatchComplete.saved_frame {data base counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (counterSeparate : ∀ slot, slot<8 → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → (base+2119552).toBitVec+BitVec.ofNat 64 slot≠
        data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ address, PutSliceSavedBytes data address →
      final.cpu.data.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address saved
  rw [completed.memory]
  apply Mem.get?_storeInt_of_ne
  intro slot inside
  obtain ⟨offset,listed,index,bounded,position⟩ := saved
  rw [position]
  exact (counterSeparate slot inside offset listed index bounded).symm

/-- Every code byte survives the actual saves, counter update and optional advice. -/
theorem PutSliceDispatchComplete.code_preserved {data base counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (owned : BitVec 64 → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    BytesAt final.cpu.data.dmem base.toBitVec readerPutSliceBytes := by
  intro index inside
  rw [completed.memory]
  exact (Mem.get?_storeInt_of_ne (putSlicePrologueData data).dmem (base+2119552).toBitVec
    (base.toBitVec+BitVec.ofNat 64 index) 8 _
    (fun slot within => put_slice_counter_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) within)).trans
    ((put_slice_prologue_frame owned data separate _ (codeOwned index inside)).trans (code index inside))

/-- Any owned byte-array representation outside the native save and counter words remains exact. -/
theorem PutSliceDispatchComplete.bytes_preserved {data base counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (owned : BitVec 64 → Prop) (address : BitVec 64) (bytes : ByteArray)
    (readable : BytesAt data.dmem address bytes.toList)
    (bytesOwned : ∀ index, index<bytes.size → owned (address+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (counterSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2119552).toBitVec+BitVec.ofNat 64 index) :
    BytesAt final.cpu.data.dmem address bytes.toList := by
  intro index inside
  exact (completed.original_frame owned separate counterSeparate _
    (bytesOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside))).trans (readable index inside)

/-- Original pending-buffer bytes survive maintenance before the output body begins. -/
theorem PutSliceDispatchComplete.buffer_frame {data base counter world final}
    (completed : PutSliceDispatchComplete data base counter world final)
    (bufferSeparate : ∀ bufferIndex, bufferIndex<65536 → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → (base+2119808).toBitVec+BitVec.ofNat 64 bufferIndex≠
        data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ index, index<65536 → final.cpu.data.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=
      data.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index) := by
  intro index inside
  rw [completed.memory]
  exact (Mem.get?_storeInt_of_ne (putSlicePrologueData data).dmem (base+2119552).toBitVec
    ((base+2119808).toBitVec+BitVec.ofNat 64 index) 8 _
    (fun slot within => put_slice_counter_buffer_disjoint base index slot inside within)).trans
    (put_slice_prologue_frame
      (fun address => ∃ bufferIndex, bufferIndex<65536 ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 bufferIndex)
      data (by
        rintro address ⟨bufferIndex,bounded,position⟩ offset listed slot within
        rw [position]
        exact bufferSeparate bufferIndex bounded offset listed slot within)
      _ ⟨index,inside,rfl⟩)

end Mochi.Machine.Mread
