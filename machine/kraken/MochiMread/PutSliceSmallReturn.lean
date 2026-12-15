import MochiMread.PutSliceSmallCopiedBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The complete native caller return and exact physical output/counter invariants. -/
structure PutSliceSmallReturn (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (bytes pending : ByteArray) (counter : UInt64) (final : MachineState) : Prop where
  caller : ByteReturn retained data data.regs.rcx.toUInt8 final
  vectors : final.data.zmms=data.zmms
  count : Mem.loadInt final.data.dmem (base+2119776).toBitVec 8=some (pending.size+data.regs.rcx.toNat : Int)
  counterWord : Mem.loadInt final.data.dmem (base+2119552).toBitVec 8=some (counter.toNat+data.regs.rcx.toNat : Int)
  buffer : BytesAt final.data.dmem (base+2119808).toBitVec
    (pending++bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList

/-- The actual four restored full-width words reconstruct every original caller register. -/
theorem PutSliceSmallBuffered.restored_frame {retained data base bytes pending counter current}
    (buffered : PutSliceSmallBuffered retained data base bytes pending counter current)
    (savedBX savedBP saved12 saved13 : Int)
    (bitsBX : BitVec.ofInt 64 savedBX=data.regs.rbx.toBitVec)
    (bitsBP : BitVec.ofInt 64 savedBP=data.regs.rbp.toBitVec)
    (bits12 : BitVec.ofInt 64 saved12=data.regs.r12.toBitVec)
    (bits13 : BitVec.ofInt 64 saved13=data.regs.r13.toBitVec) :
    WordFrame {data with dmem := current.dmem} (putSliceRestoredCaller current savedBX savedBP saved12 saved13) := by
  constructor
  · rfl
  · exact buffered.frame.vectors.trans (put_slice_prologue_vectors data)
  · apply UInt64.toBitVec_inj.mp
    change (current.regs.rsp+8+8+8+8).toBitVec=data.regs.rsp.toBitVec
    simp only [UInt64.toBitVec_add,show (8 : UInt64).toBitVec=8#64 by rfl,
      buffered.frame.stack,put_slice_saved_stack_pointer,BitVec.add_assoc,
      show 8#64+(8#64+(8#64+8#64))=32#64 by rfl]
    exact BitVec.sub_add_cancel _ _
  · apply UInt64.toBitVec_inj.mp
    exact bitsBX
  · apply UInt64.toBitVec_inj.mp
    exact bitsBP
  · apply UInt64.toBitVec_inj.mp
    exact bits12
  · apply UInt64.toBitVec_inj.mp
    exact bits13
  · change current.regs.r14=data.regs.r14
    simpa only [put_slice_prologue_registers] using buffered.frame.r14
  · change current.regs.r15=data.regs.r15
    simpa only [put_slice_prologue_registers] using buffered.frame.r15

/-- The final four POPs and RET realize the complete native caller return with all physical output invariants. -/
theorem PutSliceSmallBuffered.epilogue_exec {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (buffered : PutSliceSmallBuffered retained data base bytes pending counter current)
    (code : BytesAt current.dmem base.toBitVec readerPutSliceBytes) :
    runsWith (optionalCpuEngine errorCpu) stop
      (PutSliceSmallReturn retained data base bytes pending counter) 5 ⟨current,base+631⟩ := by
  obtain ⟨savedBX,savedBP,saved12,saved13,bxWord,bpWord,r12Word,r13Word,bitsBX,bitsBP,bits12,bits13⟩ :=
    put_slice_prologue_saved_words data
  have savedWord : ∀ offset : Nat, offset∈[0,8,16,24] →
      Mem.loadInt current.dmem ((putSlicePrologueData data).regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8=
        Mem.loadInt (putSlicePrologueData data).dmem
          ((putSlicePrologueData data).regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8 := by
    intro offset listed
    apply loadInt_frame _ 8 buffered.saved
    intro index bounded
    exact put_slice_saved_native_byte data offset index listed bounded
  have savedZero := savedWord 0 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at savedZero
  have callerReturn : Mem.loadInt current.dmem (current.regs.rsp.toBitVec+32#64) 8=some stop.toInt := by
    rw [buffered.frame.stack,put_slice_saved_stack_pointer,BitVec.sub_add_cancel,
      loadInt_frame _ 8 buffered.memory inputs.stackOwned]
    exact inputs.returnWord
  have native := put_slice_zero_epilogue_exec current base stop savedBX savedBP saved12 saved13 code
    (by
      intro offset listed
      apply inputs.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega)
    (by simpa only [buffered.frame.stack,BitVec.add_zero] using
      savedZero.trans bxWord)
    (by simpa only [buffered.frame.stack] using (savedWord 8 (by decide)).trans bpWord)
    (by simpa only [buffered.frame.stack] using (savedWord 16 (by decide)).trans r12Word)
    (by simpa only [buffered.frame.stack] using (savedWord 24 (by decide)).trans r13Word) callerReturn
  have frame := buffered.restored_frame savedBX savedBP saved12 saved13 bitsBX bitsBP bits12 bits13
  apply runsWith_post_mono (h := native)
  intro final returned
  have completed := frame.result returned
  have word := ByteReturn.ofWord retained completed
  have memory : final.data.dmem=current.dmem := completed.2.1
  refine ⟨⟨?_,?_,word.stack,word.rbx,word.rbp,word.r12,word.r13,word.r14,word.r15⟩,
    completed.2.2.1,?_,?_,?_⟩
  · simpa only [buffered.value] using word.value
  · intro address member
    exact (word.memory address member).trans (buffered.memory address member)
  · simpa only [memory] using buffered.count
  · simpa only [memory] using buffered.counterWord
  · simpa only [memory] using buffered.buffer

end Mochi.Machine.Mread
