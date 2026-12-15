import MochiMread.TextTouched
import MochiMread.TextAdviceIncrement
import MochiMread.TextAdviceLoopGuard

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual increment, table-count comparison and back edge visit each admitted slot. -/
theorem text_latin_advice_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ offset : Nat, offset∈[162,166,173] → base+.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2117992).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+1} →
      runsWith execute stop post fuel
        ⟨current,base+(if (data.regs.r8+1).toNat<count.toNat then 144 else 175)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+162⟩ := by
  apply text_latin_advice_increment_exec execute executor data base stop (fuel+2) post code
    (outside 162 (by decide))
  intro incremented incrementMemory incrementVectors incrementRegisters
  apply text_latin_advice_loop_guard_exec execute executor incremented base stop count fuel post
    (by simpa only [incrementMemory] using code)
    ⟨outside 166 (by decide),outside 173 (by decide)⟩
    (by simpa only [incrementMemory] using word)
  intro checked memory vectors registers
  have next := resume checked (memory.trans incrementMemory) (vectors.trans incrementVectors)
    (by rw [registers,incrementRegisters])
  simpa only [incrementRegisters] using next

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_advance_exec
