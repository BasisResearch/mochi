import MochiMread.TextPackedWholeFrame
import MochiMread.TextRawTransfer
import MochiMread.TextRawSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The original packed raw path reaches its slice tail call in21 native instructions, with caller saves restored. -/
theorem text_packed_raw_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (size payload : UInt64) (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some oldLength)
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56,414,421,428,432,435,436,437] →
      base+Int64.ofNat offset≠stop)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
    (resume : ∀ current : MachineData, current.dmem=(textPackedData (textPrologueData data)).dmem →
      current.zmms=data.zmms → current.regs={data.regs with
        rdi := payload
        rsi := size
        rdx := (textPackedWordsData data).regs.rdx
        rcx := (textPackedWordsData data).regs.r9
        r9 := (textPackedWordsData data).regs.r9} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+Int64.ofInt (-1568)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+21) ⟨data,base⟩ := by
  have frame := text_packed_entry_frame owned data savesSeparate localsSeparate
  have packedCode := bytesAt_frame frame codeOwned code
  have packedSize : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      (base+2113880).toBitVec 8=some (size.toNat : Int) := by
    rw [loadInt_frame _ 8 frame sizeOwned]
    exact sizeWord
  have packedPointer : Mem.loadInt (textPackedData (textPrologueData data)).dmem
      (base+2113872).toBitVec 8=some (payload.toNat : Int) := by
    rw [loadInt_frame _ 8 frame pointerOwned]
    exact pointerWord
  have entryRun := text_packed_entry_exec owned data base stop oldOffset oldLength (fuel+7) post
    code codeOwned savesSeparate slots localsSeparate offsetWritable lengthWritable
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) packed
  have continuation : ∀ current : MachineData,
      current.dmem=(textPackedData (textPrologueData data)).dmem → current.zmms=data.zmms →
      current.regs=(textPackedWordsData (textPrologueData data)).regs →
      runsWith (optionalCpuEngine textCpu) stop post (fuel+7) ⟨current,base+414⟩ := by
    intro current memory vectors registers
    have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
      rw [memory]
      exact packedCode
    have currentSize : Mem.loadInt current.dmem (base+2113880).toBitVec 8=some (size.toNat : Int) := by
      rw [memory]
      exact packedSize
    have currentPointer : Mem.loadInt current.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int) := by
      rw [memory]
      exact packedPointer
    have rbxWord : Mem.loadInt current.dmem (current.regs.rsp+16).toBitVec 8=some (data.regs.rbx.toNat : Int) := by
      rw [memory,registers,text_packed_words_registers]
      exact text_packed_prologue_rbx_word data
    have rbpWord : Mem.loadInt current.dmem (current.regs.rsp+24).toBitVec 8=some (data.regs.rbp.toNat : Int) := by
      rw [memory,registers,text_packed_words_registers]
      exact text_packed_prologue_rbp_word data
    refine text_raw_transfer_exec current base stop size payload data.regs.rbx data.regs.rbp fuel post
      currentCode currentSize currentPointer rbxWord rbpWord
      (fun offset listed => outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
    intro final finalMemory finalVectors finalRegisters
    apply resume final (finalMemory.trans memory) (finalVectors.trans vectors)
    rw [finalRegisters,registers,text_packed_words_registers,text_prologue_registers]
    simp only [textPackedWordsData,UInt64.sub_add_cancel]
  simpa only [raw,Bool.false_eq_true,ite_false,Nat.add_assoc,show 7+14=21 by decide] using
    entryRun (by simpa only [raw,Bool.false_eq_true,ite_false] using continuation)

end Mochi.Machine.Mread
