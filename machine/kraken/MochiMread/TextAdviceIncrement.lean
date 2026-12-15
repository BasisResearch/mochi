import MochiMread.TextTouched
import MochiMread.TextAdviceBegin

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual ADD increments the native mapping cursor modulo64 bits. -/
theorem text_latin_advice_increment_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+162≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+1} →
      runsWith execute stop post fuel ⟨current,base+166⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+162⟩ := by
  refine runsWith_reader_scalar_step executor outside (text_fill_fetch_162 _ base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rw [UInt64.add_comm]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_increment_exec
