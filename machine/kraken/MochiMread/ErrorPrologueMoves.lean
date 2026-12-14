import MochiMread.ErrorPushes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The two real moves retain the first two diagnostic arguments in their native registers. -/
theorem die3_message_moves_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+2≠stop ∧ base+5≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.rdi,r12 := data.regs.rsi} →
      runsWith execute stop post fuel ⟨current,base+8⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+2⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (die3_scalar_fetch_2 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (die3_scalar_fetch_5 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The emitted32-bit move saves the requested C int and clears its upper register bits. -/
theorem die3_save_status_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) (outside : base+9≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rbp := UInt64.ofBitVec ((data.regs.rcx.toBitVec.take 32).zeroExtend 64)} →
      runsWith execute stop post fuel ⟨current,base+11⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+9⟩ := by
  refine runsWith_reader_scalar_step executor outside (die3_scalar_fetch_9 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The last prologue move retains the optional third diagnostic pointer. -/
theorem die3_save_third_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) (outside : base+12≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbx := data.regs.rdx} →
      runsWith execute stop post fuel ⟨current,base+15⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+12⟩ := by
  refine runsWith_reader_scalar_step executor outside (die3_scalar_fetch_12 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
