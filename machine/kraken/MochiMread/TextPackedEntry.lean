import MochiMread.TextPackedSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original packed-cell entry reaches the selected encoding body through all14 native instructions. -/
theorem text_packed_entry_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some oldLength)
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56] →
      base+Int64.ofNat offset≠stop)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (resume : ∀ current : MachineData,
      current.dmem=(textPackedData (textPrologueData data)).dmem → current.zmms=data.zmms →
      current.regs=(textPackedWordsData (textPrologueData data)).regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.msb then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+14) ⟨data,base⟩ := by
  refine text_entry_exec owned data base stop (fuel+9) post code codeOwned savesSeparate slots
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
  intro entered memory vectors registers carry
  have argument : entered.regs.rdi=data.regs.rdi := by
    rw [registers,text_prologue_registers]
  have enteredCode : BytesAt entered.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact bytesAt_frame (text_prologue_frame owned data savesSeparate) codeOwned code
  have currentSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠entered.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index := by
    rw [registers]
    exact localsSeparate
  have currentOffset : Mem.loadInt entered.dmem entered.regs.rsp.toBitVec 8=some oldOffset := by
    rw [registers,memory]
    exact offsetWritable
  have currentLength : Mem.loadInt entered.dmem (entered.regs.rsp+8).toBitVec 8=some oldLength := by
    rw [registers,memory]
    exact lengthWritable
  simp only [packed,Bool.false_eq_true,↓reduceIte]
  refine text_packed_exec owned entered base stop oldOffset oldLength fuel post enteredCode codeOwned
    currentSeparate currentOffset currentLength
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
  intro final finalMemory finalVectors finalRegisters
  have modelMemory : final.dmem=(textPackedData (textPrologueData data)).dmem := by
    rw [finalMemory,textPackedData,textLocalStoreData,textPackedWordsData,registers,memory]
    rfl
  have modelRegisters : final.regs=(textPackedWordsData (textPrologueData data)).regs := by
    rw [finalRegisters,textPackedWordsData,registers]
    rfl
  have result := resume final modelMemory (finalVectors.trans vectors) modelRegisters
  simpa only [argument] using result

end Mochi.Machine.Mread
