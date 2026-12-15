import MochiMread.TextLatinFlushSteps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The native flush entry sets the buffer pointer and reloads the write number from its retained descriptor. -/
theorem text_latin_flush_prepare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+320≠stop ∧ base+327≠stop ∧ base+336≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2118240).toBitVec,rax := data.regs.rdi} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+339⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base+320⟩ := by
  refine text_latin_flush_buffer_exec data base stop (fuel+2) post code outside.1 ?_
  intro buffered memory vectors registers
  have bufferedCode : BytesAt buffered.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  apply text_latin_flush_padding_exec buffered base stop (fuel+1) post bufferedCode outside.2.1
  refine text_latin_flush_number_exec buffered base stop fuel post bufferedCode outside.2.2 ?_
  intro current currentMemory currentVectors currentRegisters
  apply resume current (currentMemory.trans memory) (currentVectors.trans vectors)
  simp only [currentRegisters,registers]

/-- The four original failure instructions prepare exit_group with status three and zero auxiliary arguments. -/
theorem text_latin_flush_exit_prepare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+361≠stop ∧ base+363≠stop ∧ base+368≠stop ∧ base+373≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := 0,rax := 231,rdi := 3,rdx := 0} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+376⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+4) ⟨data,base+361⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_361 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.1 (text_fill_fetch_363 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.2.1 (text_fill_fetch_368 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.2.2 (text_fill_fetch_373 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [BitVec.xor_self]

end Mochi.Machine.Mread
