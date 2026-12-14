import MochiMread.ErrorPrologueInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The stronger flush contract depends on the caller's established RAM and register frame. -/
theorem FlushR8Result.frame (owned : BitVec 64 → Prop) (caller current : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray)
    (frame : WordFrame caller current) (r8 : current.regs.r8=caller.regs.r8)
    (final : WorldState ProcessWorld)
    (result : FlushR8Result owned current base stop initial payload final) :
    FlushR8Result owned caller base stop initial payload final := by
  obtain ⟨outcome,kept⟩ := result
  refine ⟨?_,fun live => (kept live).trans r8⟩
  rcases outcome with returned | failed
  · obtain ⟨position,live,stdout,stderr,⟨value,byte⟩,vectors,count⟩ := returned
    exact Or.inl ⟨position,live,stdout,stderr,⟨value,byte.frame frame⟩,
      vectors.trans frame.vectors,count⟩
  · exact Or.inr failed

end Mochi.Machine.Mread
