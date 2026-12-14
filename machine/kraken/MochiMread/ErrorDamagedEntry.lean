import MochiMread.ErrorDamagedState

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- All seven emitted wrapper instructions execute both actual CALLs from original mapped stack words. -/
theorem damaged_entry_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (old8 old16 : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDamagedBytes)
    (helper : BytesAt data.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes)
    (helperOwned : ∀ i, i<readerDieBytes.length →
      owned ((base+Int64.ofInt (-16)).toBitVec+BitVec.ofNat 64 i))
    (separate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (slot8 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old8)
    (slot16 : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-16#64) 8=some old16)
    (outside : ∀ offset : Nat, offset ∈ [0,5,7,14] → base+Int64.ofNat offset≠stop)
    (helperOutside : ∀ offset : Nat, offset ∈ [0,2,4] →
      (base+Int64.ofInt (-16))+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=(damagedDie3Data data base).dmem →
      current.zmms=(damagedDie3Data data base).zmms →
      current.regs=(damagedDie3Data data base).regs →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+Int64.ofInt (-176)⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+7) ⟨data,base⟩ := by
  apply damaged_prepare_exec _ error_scalar_executor data base stop (fuel+4) post code
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega))
  intro arguments argsMemory argsVectors argsRegisters
  have argsCode : BytesAt arguments.dmem base.toBitVec readerDamagedBytes := by rw [argsMemory]; exact code
  have argsSlot : Mem.loadInt arguments.dmem (arguments.regs.rsp.toBitVec-8#64) 8=some old8 := by
    simpa only [argsMemory,argsRegisters] using slot8
  apply damaged_call_14_exec _ error_scalar_executor arguments base stop old8 (fuel+3) post
    argsCode (outside 14 (by decide)) argsSlot
  let first := nearCallData arguments (base+19)
  have firstFrame : ∀ p, owned p → first.dmem.get? p=data.dmem.get? p := by
    have callFrame := nearCallData_memory owned arguments (base+19) (by
      simpa only [argsRegisters] using separate)
    intro p member
    exact (callFrame p member).trans (congrArg (fun mem => mem.get? p) argsMemory)
  have firstCode : BytesAt first.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes :=
    bytesAt_frame firstFrame helperOwned helper
  have startOutside := helperOutside 0 (by decide)
  change (base+Int64.ofInt (-16))+0≠stop at startOutside
  rw [Int64.add_zero] at startOutside
  apply die_prepare_exec _ error_scalar_executor first (base+Int64.ofInt (-16)) stop (fuel+1) post firstCode
    ⟨startOutside,helperOutside 2 (by decide)⟩
  intro forwarded forwardMemory forwardVectors forwardRegisters
  have forwardCode : BytesAt forwarded.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes := by
    rw [forwardMemory]
    exact firstCode
  have forwardSlot : Mem.loadInt forwarded.dmem (forwarded.regs.rsp.toBitVec-8#64) 8=some old16 := by
    rw [forwardMemory,forwardRegisters]
    change Mem.loadInt first.dmem ((arguments.regs.rsp-8).toBitVec-8#64) 8=some old16
    rw [(error_prologue_stack_addresses arguments.regs.rsp).1]
    rw [error_push_lower_load arguments _ 16 (by decide) (by decide)]
    simpa only [argsMemory,argsRegisters] using slot16
  apply die_call_4_exec _ error_scalar_executor forwarded (base+Int64.ofInt (-16)) stop
    old16 fuel post forwardCode (helperOutside 4 (by decide)) forwardSlot
  have target : (base+Int64.ofInt (-16))+Int64.ofInt (-160)=base+Int64.ofInt (-176) := by
    simp only [Int64.add_assoc]
    rfl
  rw [target]
  apply resume
  · simp only [damagedDie3Data,first,nearCallData,eqCallData,argsMemory,argsRegisters,
      forwardMemory,forwardRegisters]
  · simp only [damagedDie3Data,first,nearCallData,eqCallData,argsVectors,forwardVectors]
  · simp only [damagedDie3Data,first,nearCallData,eqCallData,argsRegisters,forwardRegisters]

end Mochi.Machine.Mread
