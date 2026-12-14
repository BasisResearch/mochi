import MochiMread.ErrorPrologue

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The initial three saved native words are the prologue's entire RAM update. -/
theorem die3_prologue_memory (data : MachineData) :
    (die3PrologueData data).dmem=
      Mem.storeInt
        (Mem.storeInt
          (Mem.storeInt data.dmem (data.regs.rsp.toBitVec-8#64) 8 data.regs.r12.toBitVec.toInt)
          (data.regs.rsp.toBitVec-16#64) 8 data.regs.rbp.toBitVec.toInt)
        (data.regs.rsp.toBitVec-24#64) 8 data.regs.rbx.toBitVec.toInt := by
  simp only [die3PrologueData,nearCallData,eqCallData,Int64.sub_add_cancel,
    Int64.toBitVec_ofBitVec,(error_prologue_stack_addresses data.regs.rsp).1,
    (error_prologue_stack_addresses data.regs.rsp).2]

/-- Every selected original byte separated from all three saves survives the whole prologue. -/
theorem die3_prologue_memory_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i) :
    ∀ p, owned p → (die3PrologueData data).dmem.get? p=data.dmem.get? p := by
  intro p member
  rw [die3_prologue_memory]
  rw [Mem.get?_storeInt_of_ne _ _ p 8 _ (separate p member 24 (by decide)),
    Mem.get?_storeInt_of_ne _ _ p 8 _ (separate p member 16 (by decide)),
    Mem.get?_storeInt_of_ne _ _ p 8 _ (separate p member 8 (by decide))]

/-- The next actual CALL consumes the original fourth mapped stack word. -/
theorem die3_prologue_call_slot (data : MachineData) (old : Int)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-32#64) 8=some old) :
    Mem.loadInt (die3PrologueData data).dmem
      ((die3PrologueData data).regs.rsp.toBitVec-8#64) 8=some old := by
  have address : (die3PrologueData data).regs.rsp.toBitVec-8#64=data.regs.rsp.toBitVec-32#64 := by
    rw [die3_prologue_registers]
    simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_sub]
    rfl
  rw [address]
  have frame := die3_prologue_memory_frame
    (fun p => ∃ i : Nat, i<8 ∧ p=data.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 i) data (by
      rintro p ⟨i,iBound,rfl⟩ offset member j jBound
      exact error_stack_slots_ne data.regs.rsp.toBitVec 32 offset (by decide)
        (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega)
        (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega)
        i j iBound jBound)
  rw [loadInt_frame _ 8 frame (fun i bounded => ⟨i,bounded,rfl⟩)]
  exact slot

/-- A real CALL establishes its exact unsigned return word in ordinary user address space. -/
theorem error_call_return_word (data : MachineData) (returnPC : Int64)
    (nonnegative : returnPC.toInt=(returnPC.toBitVec.toNat : Int)) :
    Mem.loadInt (nearCallData data returnPC).dmem (nearCallData data returnPC).regs.rsp.toBitVec 8=
      some returnPC.toInt := by
  simp only [nearCallData,eqCallData,Int64.sub_add_cancel,UInt64.toBitVec_sub,
    show (8 : UInt64).toBitVec=8#64 by rfl]
  rw [load_stored_u64,nonnegative]
  rfl

end Mochi.Machine.Mread
