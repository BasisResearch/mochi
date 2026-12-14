import MochiMread.ErrorFlushFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native entry executes its seven-instruction prologue, real CALL and whole flush helper. -/
theorem die3_entry_flush_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (inputs : ErrorFlushInputs owned data base payload)
    (codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)
    (countSeparate : ∀ i, i<8 → ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ j, j<8 →
      (base+2121056).toBitVec+BitVec.ofNat 64 i≠
        data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (slots : ∀ offset : Nat, offset ∈ [16,24,32] →
      ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=some old) :
    Eventually errorMachine
      (FlushR8Result (ErrorFlushOwned owned (die3PrologueData data))
        (nearCallData (die3PrologueData data) (base+20))
        (base+Int64.ofInt (-832)) (base+20) initial payload)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  let prepared := die3PrologueData data
  let post := fun state : MachineState => state.data.dmem=prepared.dmem ∧
    state.data.zmms=prepared.zmms ∧ state.data.regs=prepared.regs
  obtain ⟨old8,slot8⟩ := inputs.slot
  obtain ⟨old16,slot16⟩ := slots 16 (by decide)
  obtain ⟨old24,slot24⟩ := slots 24 (by decide)
  have memberExtended : ∀ offset : Nat, offset ∈ [8,16,24] → offset ∈ [8,16,24,32] := by
    intro offset member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  have completed : runsWith (optionalCpuEngine errorCpu) (base+15) post 7 ⟨data,base⟩ := by
    apply die3_prologue_exec owned data base (base+15) old8 old16 old24 0 post
      inputs.code codeOwned
      (fun p member offset listed i bounded => separate p member offset (memberExtended offset listed) i bounded)
      slot8 slot16 slot24 (by
        intro offset member
        have bound : offset<15 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 15 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := error_cpu_block_world (base+15) post 7 ⟨data,base⟩ ⟨initial,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
  change pc=base+15 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change current.dmem=prepared.dmem ∧ current.zmms=prepared.zmms ∧ current.regs=prepared.regs at facts
  obtain ⟨memory,vectors,registers⟩ := facts
  have ready := die3_prologue_flush_inputs owned data current base payload inputs codeOwned separate
    countSeparate (slots 32 (by decide)) memory (by rw [registers])
  have flushed := die3_flush_call_world owned current base payload initial ready
  apply eventually_weaken errorMachine _ _ _ ?_ flushed
  intro final result
  have sameOwned : ErrorFlushOwned owned current=ErrorFlushOwned owned prepared := by
    funext address
    simp only [ErrorFlushOwned,registers]
  rw [sameOwned] at result
  have callMemory : (nearCallData current (base+20)).dmem=(nearCallData prepared (base+20)).dmem := by
    simp only [nearCallData,eqCallData,memory,registers]
  have callVectors : (nearCallData current (base+20)).zmms=(nearCallData prepared (base+20)).zmms := vectors
  have callRegisters : (nearCallData current (base+20)).regs=(nearCallData prepared (base+20)).regs := by
    simp only [nearCallData,eqCallData,registers]
  have frame : WordFrame (nearCallData prepared (base+20)) (nearCallData current (base+20)) :=
    ⟨callMemory,callVectors,by rw [callRegisters],by rw [callRegisters],by rw [callRegisters],
      by rw [callRegisters],by rw [callRegisters],by rw [callRegisters],by rw [callRegisters]⟩
  exact FlushR8Result.frame _ _ _ _ _ _ _ frame (by rw [callRegisters]) final result

end Mochi.Machine.Mread
