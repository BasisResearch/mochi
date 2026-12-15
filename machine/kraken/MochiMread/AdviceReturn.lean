import MochiMread.AdviceStep

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The registers needed before the four real POPs. Saved slots restore the other callee registers. -/
structure PutSlicePopFrame (data current : MachineData) : Prop where
  vectors : current.zmms=data.zmms
  stack : current.regs.rsp=(putSlicePrologueData data).regs.rsp
  r14 : current.regs.r14=data.regs.r14
  r15 : current.regs.r15=data.regs.r15

/-- Every previously sufficient full frame supplies the pre-POP frame. -/
theorem PutSlicePopFrame.of_word (data current : MachineData)
    (frame : WordFrame {putSlicePrologueData data with dmem := current.dmem} current) :
    PutSlicePopFrame data current :=
  ⟨frame.vectors.trans (put_slice_prologue_vectors data),frame.stack,
   by simpa only [put_slice_prologue_registers] using frame.r14,
   by simpa only [put_slice_prologue_registers] using frame.r15⟩

/-- The actual four restored words reconstruct the original caller independently of a void return value. -/
theorem put_slice_advice_saved_restored_frame (data current : MachineData)
    (frame : PutSlicePopFrame data current)
    (savedBX savedBP saved12 saved13 : Int)
    (bitsBX : BitVec.ofInt 64 savedBX=data.regs.rbx.toBitVec)
    (bitsBP : BitVec.ofInt 64 savedBP=data.regs.rbp.toBitVec)
    (bits12 : BitVec.ofInt 64 saved12=data.regs.r12.toBitVec)
    (bits13 : BitVec.ofInt 64 saved13=data.regs.r13.toBitVec) :
    WordFrame {data with dmem := current.dmem} (putSliceRestoredCaller current savedBX savedBP saved12 saved13) := by
  constructor
  · rfl
  · exact frame.vectors
  · apply UInt64.toBitVec_inj.mp
    change (current.regs.rsp+8+8+8+8).toBitVec=data.regs.rsp.toBitVec
    simp only [UInt64.toBitVec_add,show (8 : UInt64).toBitVec=8#64 by rfl,
      frame.stack,put_slice_saved_stack_pointer,BitVec.add_assoc,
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
    exact frame.r14
  · change current.regs.r15=data.regs.r15
    exact frame.r15


/-- The four actual POPs and RET restore the native caller, all declared original bytes and vectors. -/
theorem put_slice_advice_saved_return_exec (retained : BitVec 64 → Prop) (data current : MachineData)
    (base stop : Int64)
    (memory : ∀ address, retained address → current.dmem.get? address=data.dmem.get? address)
    (saved : ∀ address, PutSliceSavedBytes data address →
      current.dmem.get? address=(putSlicePrologueData data).dmem.get? address)
    (frame : PutSlicePopFrame data current)
    (stackOwned : ∀ index, index<8 → retained (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[631,632,633,635,637] → base+Int64.ofNat offset≠stop)
    (code : BytesAt current.dmem base.toBitVec readerPutSliceBytes) :
    runsWith (optionalCpuEngine errorCpu) stop
      (fun final => (∃ value : UInt8, ByteReturn retained data value final) ∧
        final.data.dmem=current.dmem ∧ final.data.zmms=data.zmms) 5 ⟨current,base+631⟩ := by
  obtain ⟨savedBX,savedBP,saved12,saved13,bxWord,bpWord,r12Word,r13Word,bitsBX,bitsBP,bits12,bits13⟩ :=
    put_slice_prologue_saved_words data
  have savedWord : ∀ offset : Nat, offset∈[0,8,16,24] →
      Mem.loadInt current.dmem ((putSlicePrologueData data).regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8=
        Mem.loadInt (putSlicePrologueData data).dmem
          ((putSlicePrologueData data).regs.rsp.toBitVec+BitVec.ofNat 64 offset) 8 := by
    intro offset listed
    apply loadInt_frame _ 8 saved
    intro index bounded
    exact put_slice_saved_native_byte data offset index listed bounded
  have savedZero := savedWord 0 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at savedZero
  have callerReturn : Mem.loadInt current.dmem (current.regs.rsp.toBitVec+32#64) 8=some stop.toInt := by
    rw [frame.stack,put_slice_saved_stack_pointer,BitVec.sub_add_cancel,
      loadInt_frame _ 8 memory stackOwned]
    exact returnWord
  have native := put_slice_zero_epilogue_exec current base stop savedBX savedBP saved12 saved13 code outside
    (by simpa only [frame.stack,BitVec.add_zero] using savedZero.trans bxWord)
    (by simpa only [frame.stack] using (savedWord 8 (by decide)).trans bpWord)
    (by simpa only [frame.stack] using (savedWord 16 (by decide)).trans r12Word)
    (by simpa only [frame.stack] using (savedWord 24 (by decide)).trans r13Word) callerReturn
  have restored := put_slice_advice_saved_restored_frame data current frame savedBX savedBP saved12 saved13
    bitsBX bitsBP bits12 bits13
  apply runsWith_post_mono (h := native)
  intro final returned
  have completed := restored.result returned
  have word := ByteReturn.ofWord retained completed
  refine ⟨⟨current.regs.rax.toUInt8,?_,?_,word.stack,word.rbx,word.rbp,
    word.r12,word.r13,word.r14,word.r15⟩,completed.2.1,completed.2.2.1⟩
  · exact word.value
  · intro address member
    exact (word.memory address member).trans (memory address member)

end Mochi.Machine.Mread
