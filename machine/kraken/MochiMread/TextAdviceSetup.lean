import MochiMread.TextTouched
import MochiMread.TextAdviceLea
import MochiMread.TextAdviceImmediate

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual table LEA and advice immediate retain the incoming comparison flag. -/
theorem text_latin_advice_setup_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+130≠stop ∧ base+137≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbx := (base+2118016).toUInt64,rdx := 4} →
      current.status=data.status → runsWith execute stop post fuel ⟨current,base+142⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+130⟩ := by
  apply text_latin_advice_lea_exec execute executor data base stop (fuel+1) post code outside.1
  intro addressed leaMemory leaVectors leaRegisters leaFlags
  apply text_latin_advice_immediate_exec execute executor addressed base stop fuel post
    (by simpa only [leaMemory] using code) outside.2
  intro prepared memory vectors registers flags
  apply resume
  · exact memory.trans leaMemory
  · exact vectors.trans leaVectors
  · rw [registers,leaRegisters]
  · exact flags.trans leaFlags

/-- The actual JE follows the preserved empty-table flag. -/
theorem text_latin_advice_empty_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+142≠stop)
    (resume : runsWith execute stop post fuel
      ⟨data,base+(if data.status.zf then 175 else 144)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+142⟩ := by
  refine runsWith_reader_scalar_step executor outside
    (text_fill_fetch_142 _ base code) ?_
  simp_mmap_at
  cases flag : data.status.zf
  all_goals simpa only [flag,Bool.false_eq_true,↓reduceIte,Effects.All,
    show (142+2 : Int64)=144 by rfl] using resume


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_setup_exec
#print axioms Mochi.Machine.Mread.text_latin_advice_empty_guard_exec
