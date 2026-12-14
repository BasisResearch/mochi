import MochiMread.ErrorStack

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The three real saves and four argument moves before the first flush CALL. -/
def die3PrologueData (data : MachineData) : MachineData :=
  let saved12 := nearCallData data (Int64.ofBitVec data.regs.r12.toBitVec)
  let arguments := {saved12 with
    regs := {saved12.regs with r8 := saved12.regs.rdi,r12 := saved12.regs.rsi}}
  let savedBP := nearCallData arguments (Int64.ofBitVec arguments.regs.rbp.toBitVec)
  let status := {savedBP with
    regs := {savedBP.regs with
      rbp := UInt64.ofBitVec ((savedBP.regs.rcx.toBitVec.take 32).zeroExtend 64)}}
  let savedBX := nearCallData status (Int64.ofBitVec status.regs.rbx.toBitVec)
  {savedBX with regs := {savedBX.regs with rbx := savedBX.regs.rdx}}

/-- The native prologue establishes all saved diagnostic registers. -/
theorem die3_prologue_registers (data : MachineData) :
    (die3PrologueData data).regs=
      {data.regs with
        rsp := data.regs.rsp-8-8-8
        r8 := data.regs.rdi
        r12 := data.regs.rsi
        rbp := UInt64.ofBitVec ((data.regs.rcx.toBitVec.take 32).zeroExtend 64)
        rbx := data.regs.rdx} := by
  rfl

/-- All three actual register saves retain the original vector file. -/
theorem die3_prologue_vectors (data : MachineData) :
    (die3PrologueData data).zmms=data.zmms := by
  rfl

/-- The next two stack slots are the original sixteen- and twenty-four-byte windows. -/
theorem error_prologue_stack_addresses (stack : UInt64) :
    (stack-8).toBitVec-8#64=stack.toBitVec-16#64 ∧
    (stack-8-8).toBitVec-8#64=stack.toBitVec-24#64 := by
  simp only [UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl,BitVec.sub_sub]
  exact ⟨rfl,rfl⟩

end Mochi.Machine.Mread
