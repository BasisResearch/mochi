import MochiMread.ChunkOriginalReady
import MochiMread.PutSliceBufferedFirstSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The real count clear retains the unchanged selected source under explicit source/count separation. -/
theorem PutSliceChunkOriginalReady.source_bytes {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes) :
    BytesAt current.dmem current.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  have rawBefore : BytesAt entered.dmem data.regs.rdi.toBitVec bytes.toList :=
    bytesAt_frame (ready.entry.original_frame inputs)
      (fun index bounded => inputs.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using bounded)) inputs.source
  have raw : BytesAt current.dmem data.regs.rdi.toBitVec bytes.toList := by
    intro index bounded
    rw [ready.memory]
    exact (Mem.get?_storeInt_of_ne entered.dmem (base+2119776).toBitVec
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 index) 8 0
      (separate index (by simpa only [Mochi.Impl.BA.length_toList] using bounded))).trans (rawBefore index bounded)
  have selected := put_slice_source_bytes current.dmem data.regs.rdi.toBitVec bytes
    data.regs.rdx.toNat data.regs.rcx.toNat raw inputs.lengthAdmitted inputs.offsetAdmitted
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [ready.source,UInt64.toBitVec_add,offset] using selected

/-- The actual original selected source retains its declared byte ownership after count clearing. -/
theorem PutSliceChunkOriginalReady.source_owned {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    ∀ index, index<current.regs.r9.toNat → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  intro index inside
  have lengthBound := inputs.lengthAdmitted
  have offsetBound := inputs.offsetAdmitted
  have sourceBound : data.regs.rdx.toNat+index<bytes.size := by rw [ready.length] at inside; omega
  have member := inputs.sourceOwned (data.regs.rdx.toNat+index) sourceBound
  have offset : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
  simpa only [ready.source,UInt64.toBitVec_add,offset,BitVec.ofNat_add,BitVec.add_assoc] using member

/-- The old extraction has exactly the native remaining count at the actual outer-loop head. -/
theorem PutSliceChunkOriginalReady.selected_size {retained owned data entered current base stop bytes pending counter}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter) :
    (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).size=current.regs.r9.toNat := by
  rw [ready.length]
  exact put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted

/-- Actual original resources supply the complete repeated-chunk loop's source, mapping and syscall premises. -/
theorem PutSliceChunkOriginalReady.chunks_resources
    {retained owned data entered current base stop bytes pending counter count}
    (ready : PutSliceChunkOriginalReady data entered current base)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceChunksResources current base
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)) count := by
  refine ⟨ready.code inputs,ready.source_bytes inputs separate,?_,?_,admission⟩
  · intro index bounded slot inside
    exact inputs.counterDisjoint _ (ready.source_owned inputs index
      (by simpa only [ready.selected_size inputs] using bounded)) slot inside
  · intro value
    simpa only [ready.memory,ready.entry.memory] using maps value

end Mochi.Machine.Mread
