import MochiMread.PutSliceZeroInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Every admitted empty slice executes all27 instructions from entry through its real RET. -/
theorem put_slice_zero_complete_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (inputs : PutSliceZeroInputs owned data base stop counter) :
    runsWith (optionalCpuEngine errorCpu) stop
      (U8Result {data with dmem := (putSlicePrologueData data).dmem} counter) 27 ⟨data,base⟩ := by
  let prepared := putSlicePrologueData data
  let post := U8Result {data with dmem := prepared.dmem} counter
  have preparedFrame := put_slice_prologue_frame owned data inputs.separate
  have preparedCode := bytesAt_frame preparedFrame inputs.codeOwned inputs.code
  have counterWord : Mem.loadInt prepared.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int) := by
    rw [loadInt_frame _ 8 preparedFrame inputs.counterOwned]
    exact inputs.counterWord
  have returnWord : Mem.loadInt prepared.dmem data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 preparedFrame inputs.stackOwned]
    exact inputs.returnWord
  obtain ⟨savedBX,savedBP,saved12,saved13,bxWord,bpWord,r12Word,r13Word,bitsBX,bitsBP,bits12,bits13⟩ :=
    put_slice_prologue_saved_words data
  have stackAddress : prepared.regs.rsp.toBitVec+32#64=data.regs.rsp.toBitVec := by
    change data.regs.rsp.toBitVec-8#64-8#64-8#64-8#64+32#64=data.regs.rsp.toBitVec
    simp only [BitVec.sub_sub,show 8#64+8#64+8#64+8#64=32#64 by rfl]
    rw [BitVec.sub_add_cancel]
  apply put_slice_zero_prologue_exec owned data base stop 23 post inputs.code inputs.codeOwned
    inputs.separate inputs.slots (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega)
  apply put_slice_zero_guard_exec _ error_scalar_executor prepared base stop 17 post preparedCode
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega)
    (by simpa only [prepared,put_slice_prologue_registers] using inputs.empty)
    (by simpa only [prepared,put_slice_prologue_registers] using inputs.offsetBound)
  intro guarded guardMemory guardVectors guardRegisters
  have guardedCode : BytesAt guarded.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [guardMemory] using preparedCode
  apply put_slice_zero_pointer_exec _ error_scalar_executor guarded base stop 14 post guardedCode
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega)
    (by simpa only [guardRegisters,prepared,put_slice_prologue_registers] using inputs.empty)
    (by rw [guardRegisters])
  intro pointed pointerMemory pointerFrame pointerEmpty pointerCopiedEmpty
  have pointerRAM : pointed.dmem=prepared.dmem := pointerMemory.trans guardMemory
  have pointedCode : BytesAt pointed.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [pointerRAM] using preparedCode
  have pointerCounter : Mem.loadInt pointed.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int) := by
    simpa only [pointerRAM] using counterWord
  have pointerStack : pointed.regs.rsp=prepared.regs.rsp := by
    rw [pointerFrame.stack,guardRegisters]
  apply put_slice_zero_tick_exec _ error_scalar_executor pointed base stop counter 9 post pointedCode
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega) pointerCounter pointerEmpty inputs.counterBound
  intro ticked tickMemory tickVectors tickRegisters
  have sameMemory := put_slice_zero_counter_memory pointed.dmem (base+2119552).toBitVec counter
    pointerCounter inputs.counterBound
  have tickRAM : ticked.dmem=prepared.dmem := tickMemory.trans (sameMemory.trans pointerRAM)
  have tickedCode : BytesAt ticked.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [tickRAM] using preparedCode
  apply put_slice_zero_length_exec _ error_scalar_executor ticked base stop 5 post tickedCode
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega) (by simpa only [tickRegisters] using pointerCopiedEmpty)
  intro finished finishMemory finishVectors finishRegisters
  have finalRAM : finished.dmem=prepared.dmem := finishMemory.trans tickRAM
  have finalStack : finished.regs.rsp=prepared.regs.rsp := by
    rw [finishRegisters,tickRegisters]
    exact pointerStack
  have finalRax : finished.regs.rax=counter := by rw [finishRegisters,tickRegisters]
  have finalVectors : finished.zmms=data.zmms := by
    rw [finishVectors,tickVectors,pointerFrame.vectors,guardVectors]
    exact put_slice_prologue_vectors data
  have frame : WordFrame {data with dmem := prepared.dmem}
      (putSliceRestoredCaller finished savedBX savedBP saved12 saved13) := by
    constructor
    · exact finalRAM
    · exact finalVectors
    · apply UInt64.toBitVec_inj.mp
      change (putSliceRestoredCaller finished savedBX savedBP saved12 saved13).regs.rsp.toBitVec=
        data.regs.rsp.toBitVec
      simp only [putSliceRestoredCaller,UInt64.toBitVec_add,
        show (8 : UInt64).toBitVec=8#64 by rfl,finalStack,BitVec.add_assoc]
      simpa only [show 8#64+(8#64+(8#64+8#64))=32#64 by rfl] using stackAddress
    · apply UInt64.toBitVec_inj.mp
      exact bitsBX
    · apply UInt64.toBitVec_inj.mp
      exact bitsBP
    · apply UInt64.toBitVec_inj.mp
      exact bits12
    · apply UInt64.toBitVec_inj.mp
      exact bits13
    · change finished.regs.r14=data.regs.r14
      rw [finishRegisters,tickRegisters,pointerFrame.r14,guardRegisters]
      rfl
    · change finished.regs.r15=data.regs.r15
      rw [finishRegisters,tickRegisters,pointerFrame.r15,guardRegisters]
      rfl
  have native := put_slice_zero_epilogue_exec finished base stop savedBX savedBP saved12 saved13
    (by simpa only [finalRAM] using preparedCode)
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega)
    (by simpa only [finalRAM,finalStack,prepared] using bxWord)
    (by simpa only [finalRAM,finalStack,prepared] using bpWord)
    (by simpa only [finalRAM,finalStack,prepared] using r12Word)
    (by simpa only [finalRAM,finalStack,prepared] using r13Word)
    (by simpa only [finalRAM,finalStack,stackAddress] using returnWord)
  apply runsWith_post_mono (h := native)
  intro final returned
  have completed := frame.result returned
  simpa only [post,finalRax] using completed

end Mochi.Machine.Mread
