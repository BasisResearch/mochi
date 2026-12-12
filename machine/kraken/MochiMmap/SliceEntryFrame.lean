import MochiMmap.SliceSave
import MochiMmap.SliceEntry
import MochiMmap.ArrayReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem NatArgument.zero_word {a : UInt64} (h : NatArgument 0 a) : offsetWord a = 0 := by
  have ha : a = 1 := by
    apply UInt64.toNat_inj.mp
    simpa [NatArgument] using h
  subst a
  decide

/-- The wrapper's frame gives the same four-register save memory. -/
theorem WordFrame.slice_saved_memory {d e : MachineData} (h : WordFrame d e) :
    (sliceSavedData e).dmem = (sliceSavedData d).dmem := by
  simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,h.memory,h.stack,h.r13,h.r12,h.rbp,h.rbx]

theorem WordFrame.slice_saved_rsp {d e : MachineData} (h : WordFrame d e) :
    (sliceSavedData e).regs.rsp = (sliceSavedData d).regs.rsp := by
  simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,h.stack]

theorem ArrayReturn.word_frame {owned : BitVec 64 → Prop} {d e : MachineData}
    {B : ByteArray} {t : MachineState} (hframe : WordFrame d e)
    (h : ArrayReturn owned e B t) : ArrayReturn owned d B t := by
  refine ⟨h.array,?_,?_,h.rbx.trans hframe.rbx,h.rbp.trans hframe.rbp,
    h.r12.trans hframe.r12,h.r13.trans hframe.r13,h.r14.trans hframe.r14,h.r15.trans hframe.r15⟩
  · simpa only [hframe.memory] using h.memory
  · simpa only [hframe.stack] using h.stack

end Mochi.Machine.Mmap
