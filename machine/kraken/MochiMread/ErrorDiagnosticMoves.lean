import MochiMread.ErrorEntryFlush

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The real post-flush move restores the preserved first diagnostic pointer as the string argument. -/
theorem die3_first_message_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) (outside : base+20≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := data.regs.r8} →
      runsWith execute stop post fuel ⟨current,base+23⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+20⟩ := by
  refine runsWith_reader_scalar_step executor outside (die3_scalar_fetch_20 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The fixed diagnostic skips both null optional strings and prepares its newline byte. -/
theorem die3_fixed_suffix_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [28,31,41,44,54] → base+Int64.ofNat offset≠stop)
    (second : data.regs.r12=0) (third : data.regs.rbx=0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := 10} →
      runsWith execute stop post fuel ⟨current,base+59⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+28⟩ := by
  refine runsWith_reader_scalar_step executor (outside 28 (by decide)) (die3_scalar_fetch_28 _ base code) ?_
  simp_mmap_at
  intro firstAuxiliary
  refine runsWith_reader_scalar_step executor (outside 31 (by decide)) (die3_scalar_fetch_31 _ base code) ?_
  simp_mmap_at
  simp only [second,show (0 : UInt64).toBitVec=0#64 by rfl,
    show (0#64==0#64)=true by rfl,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 41 (by decide)) (die3_scalar_fetch_41 _ base code) ?_
  simp_mmap_at
  intro secondAuxiliary
  refine runsWith_reader_scalar_step executor (outside 44 (by decide)) (die3_scalar_fetch_44 _ base code) ?_
  simp_mmap_at
  simp only [third,show (0 : UInt64).toBitVec=0#64 by rfl,
    show (0#64==0#64)=true by rfl,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 54 (by decide)) (die3_scalar_fetch_54 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
