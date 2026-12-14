import MochiMread.ErrorSuffixWrite

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The whole string result derives every physical input for the following native newline CALL. -/
theorem die3_string_byte_inputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorStringInputs owned data base text)
    (codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (helper : BytesAt data.dmem (base+Int64.ofInt (-128)).toBitVec putCharBytes)
    (helperOwned : ∀ i, i<putCharBytes.length →
      owned ((base+Int64.ofInt (-128)).toBitVec+BitVec.ofNat 64 i))
    (short : text.length<65536)
    (returnNonnegative : (base+64).toInt=((base+64).toBitVec.toNat : Int))
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] →
      (base+Int64.ofInt (-128))+Int64.ofNat offset≠base+64)
    (final : WorldState ProcessWorld)
    (result : ErrorStringMappedResult (ErrorFlushOwned owned data) (nearCallData data (base+28))
      (base+Int64.ofInt (-560)) (base+28) ByteArray.empty text ⟨initial,none⟩ final) :
    ∃ pending : ByteArray, pending.toList=text ∧ StringFrame owned data final.cpu.data ∧
      ErrorByteInputs owned final.cpu.data base pending := by
  obtain ⟨⟨position,sameWorld,⟨value,returned⟩,vectors,pending,bound,count,bytes,represented⟩,mapped⟩ := result
  have frame := error_call_return_frame owned data (base+28) value final.cpu inputs.callSeparate returned vectors
  have finalStack : final.cpu.data.regs.rsp=data.regs.rsp := frame.registers.stack
  have pendingText : pending.toList=text := by
    simpa only [ByteArray.toList_empty,List.nil_append] using represented
  have pendingSize : pending.size=text.length := by
    have lengths := congrArg List.length pendingText
    simpa only [Mochi.Impl.BA.length_toList] using lengths
  have pendingShort : pending.size<65536 := by rw [pendingSize]; exact short
  have countAddress : ((base+Int64.ofInt (-560))+2121616).toBitVec=(base+2121056).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  have bufferAddress : ((base+Int64.ofInt (-560))+2121648).toBitVec=(base+2121088).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  rw [countAddress] at count
  rw [bufferAddress] at bytes mapped
  refine ⟨pending,pendingText,frame,?_,?_,?_,pendingShort,helperOwned,count,?_,?_,?_,
    inputs.countDisjoint,?_,?_,?_,returnNonnegative,outside⟩
  · exact bytesAt_frame frame.memory codeOwned inputs.code
  · exact bytesAt_frame frame.memory helperOwned helper
  · exact bytes
  · obtain ⟨byte,readable⟩ := mapped pending.size pendingShort
    rw [Mem.loadInt_one,readable]
    exact ⟨_,rfl⟩
  · exact error_call_return_slot owned data (base+28) value final.cpu returned
  · simpa only [finalStack] using inputs.callSeparate
  · intro p member
    exact inputs.bufferDisjoint p member pending.size pendingShort
  · simpa only [finalStack] using inputs.countStackDisjoint
  · simpa only [finalStack] using inputs.bufferStackDisjoint

end Mochi.Machine.Mread
