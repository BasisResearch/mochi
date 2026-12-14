import MochiMread.ErrorDiagnosticMoves

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Original physical code, source and empty buffer immediately before the real string CALL. -/
structure ErrorStringInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) : Prop where
  code : BytesAt data.dmem base.toBitVec readerDie3Bytes
  helper : BytesAt data.dmem (base+Int64.ofInt (-560)).toBitVec putStringBytes
  source : BytesAt data.dmem data.regs.rdi.toBitVec (text++[0])
  helperOwned : ∀ i, i<putStringBytes.length →
    owned ((base+Int64.ofInt (-560)).toBitVec+BitVec.ofNat 64 i)
  sourceOwned : ∀ i, i<(text++[0]).length → owned (data.regs.rdi.toBitVec+BitVec.ofNat 64 i)
  countWord : Mem.loadInt data.dmem (base+2121056).toBitVec 8=some 0
  mapped : ∀ i, i<65536 → ∃ byte : UInt8,
    data.dmem.get? ((base+2121088).toBitVec+BitVec.ofNat 64 i)=some byte
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  callSeparate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  countDisjoint : ∀ p, owned p → ∀ i, i<8 → p≠(base+2121056).toBitVec+BitVec.ofNat 64 i
  bufferDisjoint : ∀ p, owned p → ∀ i, i<65536 → p≠(base+2121088).toBitVec+BitVec.ofNat 64 i
  countStackDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i≠(base+2121056).toBitVec+BitVec.ofNat 64 j
  bufferStackDisjoint : ∀ i, i<8 → ∀ j, j<65536 →
    data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i≠(base+2121088).toBitVec+BitVec.ofNat 64 j
  returnNonnegative : (base+28).toInt=((base+28).toBitVec.toNat : Int)
  outside : ∀ offset : Nat, offset<148 →
    (base+Int64.ofInt (-560))+Int64.ofNat offset≠base+28
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [99,144] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,(base+Int64.ofInt (-560))+Int64.ofNat offset⟩ ∧
      input.pending=output ∧ Admitted input

/-- The emitted CALL derives the whole string helper's stable resources and real return word. -/
theorem die3_string_resources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) (inputs : ErrorStringInputs owned data base text) :
    StringResources (ErrorFlushOwned owned data) (nearCallData data (base+28))
      (base+Int64.ofInt (-560)) (base+28) := by
  have memory := nearCallData_memory owned data (base+28) inputs.callSeparate
  have countAddress : ((base+Int64.ofInt (-560))+2121616).toBitVec=(base+2121056).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  have bufferAddress : ((base+Int64.ofInt (-560))+2121648).toBitVec=(base+2121088).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  refine ⟨bytesAt_frame memory inputs.helperOwned inputs.helper,
    (fun i bounded => Or.inl (inputs.helperOwned i bounded)),?_,?_,?_,
    error_call_return_word data (base+28) inputs.returnNonnegative,inputs.outside,inputs.admission⟩
  · intro i bounded
    right
    refine ⟨i,bounded,?_⟩
    simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  · intro p member i bounded
    rw [bufferAddress]
    rcases member with kept | ⟨j,jBound,rfl⟩
    · exact inputs.bufferDisjoint p kept i bounded
    · exact inputs.bufferStackDisjoint j jBound i bounded
  · intro p member i bounded
    rw [countAddress]
    rcases member with kept | ⟨j,jBound,rfl⟩
    · exact inputs.countDisjoint p kept i bounded
    · exact inputs.countStackDisjoint j jBound i bounded

/-- The CALL retains the physical empty count and every mapped output-buffer byte. -/
theorem die3_string_pending (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) (inputs : ErrorStringInputs owned data base text) :
    StringPending (ErrorFlushOwned owned data) (nearCallData data (base+28))
      (base+Int64.ofInt (-560)) ByteArray.empty (nearCallData data (base+28)) := by
  have countAddress : ((base+Int64.ofInt (-560))+2121616).toBitVec=(base+2121056).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  have bufferAddress : ((base+Int64.ofInt (-560))+2121648).toBitVec=(base+2121088).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  refine ⟨StringFrame.refl _ _,by decide,?_,?_,?_⟩
  · rw [countAddress,error_stack_load_frame data (base+28) (base+2121056).toBitVec (by
      intro i iBound j jBound
      exact Ne.symm (inputs.countStackDisjoint j jBound i iBound))]
    exact inputs.countWord
  · intro i bounded
    simp only [ByteArray.toList_empty,List.length_nil] at bounded
    omega
  · intro i bounded
    rw [bufferAddress]
    obtain ⟨byte,mapped⟩ := inputs.mapped i bounded
    refine ⟨byte,?_⟩
    have frame := nearCallData_memory
      (fun p => ∃ j : Nat, j<65536 ∧ p=(base+2121088).toBitVec+BitVec.ofNat 64 j)
      data (base+28) (by
        rintro p ⟨j,jBound,rfl⟩ k kBound
        exact Ne.symm (inputs.bufferStackDisjoint k kBound j jBound))
    exact (frame _ ⟨i,bounded,rfl⟩).trans mapped

end Mochi.Machine.Mread
