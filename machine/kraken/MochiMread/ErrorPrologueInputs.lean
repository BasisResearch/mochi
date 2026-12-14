import MochiMread.ErrorFlushCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The first helper's CALL uses the original thirty-two-byte stack window. -/
theorem die3_prologue_call_address (data : MachineData) :
    (die3PrologueData data).regs.rsp.toBitVec-8#64=data.regs.rsp.toBitVec-32#64 := by
  rw [die3_prologue_registers]
  simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_sub]
  rfl

/-- Original physical code, count, payload and fourth stack word derive the first CALL's inputs. -/
theorem die3_prologue_flush_inputs (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (inputs : ErrorFlushInputs owned data base payload)
    (codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)
    (countSeparate : ∀ i, i<8 → ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ j, j<8 →
      (base+2121056).toBitVec+BitVec.ofNat 64 i≠
        data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (slot32 : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-32#64) 8=some old)
    (memory : current.dmem=(die3PrologueData data).dmem)
    (stack : current.regs.rsp=(die3PrologueData data).regs.rsp) :
    ErrorFlushInputs owned current base payload := by
  have memberExtended : ∀ offset : Nat, offset ∈ [8,16,24] → offset ∈ [8,16,24,32] := by
    intro offset member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  have frame : ∀ p, owned p → current.dmem.get? p=data.dmem.get? p := by
    rw [memory]
    exact die3_prologue_memory_frame owned data
      (fun p member offset listed i bounded => separate p member offset (memberExtended offset listed) i bounded)
  refine ⟨bytesAt_frame frame codeOwned inputs.code,
    bytesAt_frame frame inputs.helperOwned inputs.helper,
    bytesAt_frame frame inputs.payloadOwned inputs.payloadRead,
    inputs.limit,inputs.helperOwned,inputs.payloadOwned,?_,?_,?_,inputs.countDisjoint,?_,
    inputs.returnNonnegative,inputs.outside,inputs.admission⟩
  · rw [memory]
    have countFrame := die3_prologue_memory_frame
      (fun p => ∃ i : Nat, i<8 ∧ p=(base+2121056).toBitVec+BitVec.ofNat 64 i) data (by
        rintro p ⟨i,iBound,rfl⟩ offset member j jBound
        exact countSeparate i iBound offset (memberExtended offset member) j jBound)
    rw [loadInt_frame _ 8 countFrame (fun i bounded => ⟨i,bounded,rfl⟩)]
    exact inputs.countWord
  · obtain ⟨old,slot⟩ := slot32
    refine ⟨old,?_⟩
    rw [memory,stack]
    exact die3_prologue_call_slot data old slot
  · intro p member i bounded
    rw [stack,die3_prologue_call_address]
    exact separate p member 32 (by decide) i bounded
  · intro i iBound j jBound
    rw [stack,die3_prologue_call_address]
    exact Ne.symm (countSeparate j jBound 32 (by decide) i iBound)

end Mochi.Machine.Mread
