import MochiMread.TextLatinFlushFailure

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original successful-flush tail prepares the first encoded byte at count zero. -/
theorem text_latin_flush_finish_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+354≠stop ∧ base+359≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rcx := 1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+239⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+354⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_354 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2 (text_fill_fetch_359 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
