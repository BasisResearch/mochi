import MochiMread.AdviceIncrement
import MochiMread.AdviceLoopGuard

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual increment, table-count comparison and back edge visit each admitted slot. -/
theorem put_slice_advice_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[211,215,222] → base+.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2119560).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := data.regs.r10+1} →
      runsWith execute stop post fuel
        ⟨current,base+(if (data.regs.r10+1).toNat<count.toNat then 192 else 224)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+211⟩ := by
  apply put_slice_advice_increment_exec execute executor data base stop (fuel+2) post code
    (outside 211 (by decide))
  intro incremented incrementMemory incrementVectors incrementRegisters
  apply put_slice_advice_loop_guard_exec execute executor incremented base stop count fuel post
    (by simpa only [incrementMemory] using code)
    ⟨outside 215 (by decide),outside 222 (by decide)⟩
    (by simpa only [incrementMemory] using word)
  intro checked memory vectors registers
  have next := resume checked (memory.trans incrementMemory) (vectors.trans incrementVectors)
    (by rw [registers,incrementRegisters])
  simpa only [incrementRegisters] using next

end Mochi.Machine.Mread
