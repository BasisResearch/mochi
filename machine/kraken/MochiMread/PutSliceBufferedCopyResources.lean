import MochiMread.PutSliceBufferedCopyReady

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual inline syscall loop retains every selected original source and caller byte. -/
theorem PutSliceFullCopyReady.original_frame {retained owned data entered before current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    ∀ address, owned address → current.dmem.get? address=data.dmem.get? address := by
  rw [ready.frame.memory,ready.start.memory]
  exact ready.start.entered.buffered_original_frame inputs

/-- All actual saved words retain their original PUSH values through the inline flush. -/
theorem PutSliceFullCopyReady.saved_frame {retained owned data entered before current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  rw [ready.frame.memory,ready.start.memory]
  exact ready.start.entered.buffered_saved_frame inputs

/-- The exact nonwrapping touched-count store remains readable after the inline flush. -/
theorem PutSliceFullCopyReady.counter_word {retained owned data entered before current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (counter.toNat+data.regs.rcx.toNat : Int) := by
  rw [ready.frame.memory,ready.start.memory,ready.start.entered.memory]
  have loaded := load_stored_u64 (putSlicePrologueData data).dmem (base+2119552).toBitVec
    (data.regs.rcx+counter).toBitVec
  change Mem.loadInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
    (data.regs.rcx+counter).toBitVec.toInt) (base+2119552).toBitVec 8=
      some ((data.regs.rcx+counter).toNat : Int) at loaded
  simpa only [inputs.counter_sum.1,Int.natCast_add] using loaded

/-- The inline flush leaves the physical pending-count word readable until the actual copy store updates it. -/
theorem PutSliceFullCopyReady.count_word {retained owned data entered before current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
  rw [loadInt_frame _ 8 (ready.original_frame inputs) inputs.countOwned]
  exact inputs.countWord

/-- Every destination byte remains mapped after the actual full-buffer write. -/
theorem PutSliceFullCopyReady.buffer_writable {retained owned data entered before current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    ∀ index, index<65536 → ∃ previous : Int,
      Mem.loadInt current.dmem ((base+2119808).toBitVec+BitVec.ofNat 64 index) 1=some previous := by
  intro index bounded
  obtain ⟨byte,loaded⟩ := inputs.bufferMapped index bounded
  refine ⟨(byte.toNat : Int),?_⟩
  rw [Mem.loadInt_one,ready.frame.memory,ready.start.memory,
    ready.start.entered.buffered_buffer_frame inputs index bounded,loaded]
  rfl

/-- Inline writes and scalar dispatch preserve the actual prologue's complete callee-register frame. -/
theorem PutSliceFullCopyReady.caller_frame {data entered before current base counter}
    (ready : PutSliceFullCopyReady data entered before current base counter) :
    WordFrame {putSlicePrologueData data with dmem := current.dmem} current := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (ready.frame.vectors.trans (ready.start.vectors.trans ready.start.entered.vectors)).trans
      (put_slice_prologue_vectors data).symm
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.stack
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.rbx
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.rbp
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.r12
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.r13
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.r14
  · simpa only [ready.start.registers,ready.start.entered.registers] using ready.frame.r15

/-- Every byte needed across the native copy is separated from the full destination buffer. -/
theorem PutSliceBufferedInputs.copy_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceCopyOwned owned data base address → ∀ index, index<65536 →
      address≠(base+2119808).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  rcases member with stableOrSaved | counterByte
  · rcases stableOrSaved with stable | saved
    · exact inputs.destinationDisjoint address stable index bounded
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
        (Or.inr (Or.inl ⟨index,bounded,rfl⟩))
  · obtain ⟨slot,inside,position⟩ := counterByte
    rw [position]
    exact (put_slice_counter_buffer_disjoint base index slot bounded inside).symm

/-- The actual count-word store avoids selected caller bytes, all saved words and every touched-counter byte. -/
theorem PutSliceBufferedInputs.return_count_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceCopyOwned retained data base address → ∀ index, index<8 →
      address≠(base+2119776).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  rcases member with stableOrSaved | counterByte
  · rcases stableOrSaved with stable | saved
    · exact inputs.countDisjoint address stable index bounded
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
        (Or.inl (inputs.countOwned index bounded))
  · obtain ⟨slot,inside,position⟩ := counterByte
    rw [position]
    exact (inputs.counterDisjoint _ (inputs.countOwned index bounded) slot inside).symm

end Mochi.Machine.Mread
