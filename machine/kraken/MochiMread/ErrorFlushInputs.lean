import MochiMread.ErrorPrologueMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Selected original bytes and the return word written by the actual flush CALL. -/
def ErrorFlushOwned (owned : BitVec 64 → Prop) (data : MachineData) (address : BitVec 64) : Prop :=
  owned address ∨ ∃ i : Nat, i<8 ∧ address=data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- Physical RAM and Linux admission immediately before the actual flush CALL. -/
structure ErrorFlushInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerDie3Bytes
  helper : BytesAt data.dmem (base+Int64.ofInt (-832)).toBitVec flushBytes
  payloadRead : BytesAt data.dmem (base+2121088).toBitVec payload.toList
  limit : payload.size≤65536
  helperOwned : ∀ i, i<flushBytes.length →
    owned ((base+Int64.ofInt (-832)).toBitVec+BitVec.ofNat 64 i)
  payloadOwned : ∀ i, i<payload.toList.length → owned ((base+2121088).toBitVec+BitVec.ofNat 64 i)
  countWord : Mem.loadInt data.dmem (base+2121056).toBitVec 8=some (payload.size : Int)
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  callSeparate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  countDisjoint : ∀ p, owned p → ∀ i, i<8 → p≠(base+2121056).toBitVec+BitVec.ofNat 64 i
  countStackDisjoint : ∀ i, i<8 → ∀ j, j<8 →
    data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i≠(base+2121056).toBitVec+BitVec.ofNat 64 j
  returnNonnegative : (base+20).toInt=((base+20).toBitVec.toNat : Int)
  outside : ∀ offset : Nat, offset<84 →
    (base+Int64.ofInt (-832))+Int64.ofNat offset≠base+20
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [43,65] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,(base+Int64.ofInt (-832))+Int64.ofNat offset⟩ ∧
      input.pending=output ∧ Admitted input

/-- The actual CALL derives all flush resources from the original readable RAM. -/
theorem die3_flush_resources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (inputs : ErrorFlushInputs owned data base payload) :
    FlushResources (ErrorFlushOwned owned data) (nearCallData data (base+20))
      (base+Int64.ofInt (-832)) (base+20) payload := by
  have memory := nearCallData_memory owned data (base+20) inputs.callSeparate
  have countAddress : ((base+Int64.ofInt (-832))+2121888).toBitVec=(base+2121056).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  have payloadAddress : ((base+Int64.ofInt (-832))+2121920).toBitVec=(base+2121088).toBitVec := by
    simp only [Int64.add_assoc]
    rfl
  refine ⟨bytesAt_frame memory inputs.helperOwned inputs.helper,?_,inputs.limit,
    (fun i bounded => Or.inl (inputs.helperOwned i bounded)),?_,?_,?_,
    error_call_return_word data (base+20) inputs.returnNonnegative,inputs.outside,inputs.admission⟩
  · rw [payloadAddress]
    exact bytesAt_frame memory inputs.payloadOwned inputs.payloadRead
  · intro i bounded
    right
    refine ⟨i,bounded,?_⟩
    simp only [nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl]
  · intro p member i bounded
    rw [countAddress]
    rcases member with kept | ⟨j,jBound,rfl⟩
    · exact inputs.countDisjoint p kept i bounded
    · exact inputs.countStackDisjoint j jBound i bounded
  · rw [countAddress]
    rw [error_stack_load_frame data (base+20) (base+2121056).toBitVec (by
      intro i iBound j jBound
      exact Ne.symm (inputs.countStackDisjoint j jBound i iBound))]
    exact inputs.countWord

end Mochi.Machine.Mread
