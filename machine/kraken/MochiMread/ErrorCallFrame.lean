import MochiMread.ErrorStringMappedCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- An actual pushed CALL and returned native frame restore the original caller's selected resources. -/
theorem error_call_return_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (returnPC : Int64) (value : UInt8) (final : MachineState)
    (separate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (returned : ByteReturn (ErrorFlushOwned owned data) (nearCallData data returnPC) value final)
    (vectors : final.data.zmms=data.zmms) :
    StringFrame owned data final.data := by
  have stack : final.data.regs.rsp=data.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    have returnedStack := returned.stack
    change final.data.regs.rsp.toBitVec=(data.regs.rsp-8).toBitVec+8#64 at returnedStack
    simpa only [UInt64.toBitVec_sub,
      show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_add_cancel] using returnedStack
  refine ⟨⟨rfl,vectors,stack,returned.rbx,returned.rbp,returned.r12,
    returned.r13,returned.r14,returned.r15⟩,?_⟩
  have callFrame := nearCallData_memory owned data returnPC separate
  intro p member
  exact (returned.memory p (Or.inl member)).trans (callFrame p member)

/-- The helper's real return word remains mapped for the following CALL at the same stack depth. -/
theorem error_call_return_slot (owned : BitVec 64 → Prop) (data : MachineData)
    (returnPC : Int64) (value : UInt8) (final : MachineState)
    (returned : ByteReturn (ErrorFlushOwned owned data) (nearCallData data returnPC) value final) :
    ∃ old, Mem.loadInt final.data.dmem (final.data.regs.rsp.toBitVec-8#64) 8=some old := by
  have stack : final.data.regs.rsp.toBitVec=data.regs.rsp.toBitVec := by
    have returnedStack := returned.stack
    change final.data.regs.rsp.toBitVec=(data.regs.rsp-8).toBitVec+8#64 at returnedStack
    simpa only [UInt64.toBitVec_sub,
      show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_add_cancel] using returnedStack
  obtain ⟨old,loaded,bits⟩ := nearCallData_returnPC data returnPC
  refine ⟨old,?_⟩
  rw [stack]
  have same : Mem.loadInt final.data.dmem (data.regs.rsp.toBitVec-8#64) 8=
      Mem.loadInt (nearCallData data returnPC).dmem (data.regs.rsp.toBitVec-8#64) 8 := by
    apply Mem.loadInt_congr
    intro i bounded
    exact returned.memory _ (Or.inr ⟨i,bounded,rfl⟩)
  rw [same]
  simpa only [nearCallData,eqCallData,UInt64.toBitVec_sub,
    show (8 : UInt64).toBitVec=8#64 by rfl] using loaded

end Mochi.Machine.Mread
