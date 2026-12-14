import MochiMread.ErrorPrologueState

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- All seven actual prologue instructions follow from the original three mapped stack words. -/
theorem die3_prologue_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (old8 old16 old24 : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i)
    (slot8 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old8)
    (slot16 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-16#64) 8=some old16)
    (slot24 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-24#64) 8=some old24)
    (outside : ∀ offset : Nat, offset ∈ [0,2,5,8,9,11,12] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=(die3PrologueData data).dmem →
      current.zmms=(die3PrologueData data).zmms → current.regs=(die3PrologueData data).regs →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+15⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+7) ⟨data,base⟩ := by
  let first := nearCallData data (Int64.ofBitVec data.regs.r12.toBitVec)
  have firstFrame : ∀ p, owned p → first.dmem.get? p=data.dmem.get? p :=
    nearCallData_memory owned data _ (fun p member i bounded =>
      separate p member 8 (by decide) i bounded)
  have firstCode : BytesAt first.dmem base.toBitVec readerDie3Bytes :=
    bytesAt_frame firstFrame codeOwned code
  apply (by simpa only [Int64.add_zero] using
    die3_push_r12_exec data base stop old8 (fuel+6) post code (outside 0 (by decide)) slot8)
  apply die3_message_moves_exec _ error_scalar_executor first base stop (fuel+4) post firstCode
    ⟨outside 2 (by decide),outside 5 (by decide)⟩
  intro arguments argsMemory argsVectors argsRegisters
  have argsCode : BytesAt arguments.dmem base.toBitVec readerDie3Bytes := by
    rw [argsMemory]
    exact firstCode
  have argsSlot : Mem.loadInt arguments.dmem (arguments.regs.rsp.toBitVec-8#64) 8=some old16 := by
    rw [argsMemory,argsRegisters]
    change Mem.loadInt first.dmem ((data.regs.rsp-8).toBitVec-8#64) 8=some old16
    rw [(error_prologue_stack_addresses data.regs.rsp).1]
    rw [error_push_lower_load data _ 16 (by decide) (by decide)]
    exact slot16
  let second := nearCallData arguments (Int64.ofBitVec arguments.regs.rbp.toBitVec)
  have secondFrame : ∀ p, owned p → second.dmem.get? p=arguments.dmem.get? p := by
    apply nearCallData_memory
    intro p member i bounded
    rw [argsRegisters]
    change p≠(data.regs.rsp-8).toBitVec-8#64+BitVec.ofNat 64 i
    rw [(error_prologue_stack_addresses data.regs.rsp).1]
    exact separate p member 16 (by decide) i bounded
  have secondCode : BytesAt second.dmem base.toBitVec readerDie3Bytes :=
    bytesAt_frame secondFrame codeOwned argsCode
  apply die3_push_rbp_exec arguments base stop old16 (fuel+3) post argsCode (outside 8 (by decide)) argsSlot
  apply die3_save_status_exec _ error_scalar_executor second base stop (fuel+2) post secondCode
    (outside 9 (by decide))
  intro status statusMemory statusVectors statusRegisters
  have statusCode : BytesAt status.dmem base.toBitVec readerDie3Bytes := by
    rw [statusMemory]
    exact secondCode
  have statusSlot : Mem.loadInt status.dmem (status.regs.rsp.toBitVec-8#64) 8=some old24 := by
    rw [statusMemory,statusRegisters]
    change Mem.loadInt second.dmem ((arguments.regs.rsp-8).toBitVec-8#64) 8=some old24
    rw [(error_prologue_stack_addresses arguments.regs.rsp).1]
    rw [error_push_lower_load arguments _ 16 (by decide) (by decide)]
    rw [argsMemory,argsRegisters]
    change Mem.loadInt first.dmem ((data.regs.rsp-8).toBitVec-16#64) 8=some old24
    have address : (data.regs.rsp-8).toBitVec-16#64=data.regs.rsp.toBitVec-24#64 := by
      simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_sub]
      rfl
    rw [address,error_push_lower_load data _ 24 (by decide) (by decide)]
    exact slot24
  let third := nearCallData status (Int64.ofBitVec status.regs.rbx.toBitVec)
  have thirdFrame : ∀ p, owned p → third.dmem.get? p=status.dmem.get? p := by
    apply nearCallData_memory
    intro p member i bounded
    rw [statusRegisters]
    change p≠(arguments.regs.rsp-8).toBitVec-8#64+BitVec.ofNat 64 i
    rw [argsRegisters]
    change p≠(data.regs.rsp-8-8).toBitVec-8#64+BitVec.ofNat 64 i
    rw [(error_prologue_stack_addresses data.regs.rsp).2]
    exact separate p member 24 (by decide) i bounded
  have thirdCode : BytesAt third.dmem base.toBitVec readerDie3Bytes :=
    bytesAt_frame thirdFrame codeOwned statusCode
  apply die3_push_rbx_exec status base stop old24 (fuel+1) post statusCode (outside 11 (by decide)) statusSlot
  apply die3_save_third_exec _ error_scalar_executor third base stop fuel post thirdCode
    (outside 12 (by decide))
  intro current memory vectors registers
  apply resume current
  · simpa only [die3PrologueData,first,second,third,nearCallData,eqCallData,
      argsMemory,argsRegisters,statusMemory,statusRegisters] using memory
  · simpa only [die3PrologueData,first,second,third,nearCallData,eqCallData,
      argsVectors,statusVectors] using vectors
  · simpa only [die3PrologueData,first,second,third,nearCallData,eqCallData,
      argsRegisters,statusRegisters] using registers

end Mochi.Machine.Mread
