import MochiMread.Word
import MochiMmap.U64Loop
import MochiMmap.Execute

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
attribute [local irreducible] returns returnsWith

/-- The word helper retains the caller frame across volatile-register preparation. -/
theorem read_word_frame_returns (before current : MachineData) (frame : WordFrame before current)
    (base stop : Int64) (value : Int)
    (code : BytesAt current.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (readable : Mem.loadInt current.dmem (current.regs.rdi.toBitVec+current.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result before (UInt64.ofBitVec (BitVec.ofInt 64 value))) 2 ⟨current,base⟩ := by
  have run : returnsWith fetch stop (U8Result current (UInt64.ofBitVec (BitVec.ofInt 64 value))) 2 ⟨current,base⟩ := by
    simpa only [returnsWith_base] using read_word_returns current base stop value code outside readable returnWord
  have completed := returnsWith_post_mono (fun final returned => frame.result returned) run
  simpa only [returnsWith_base] using completed

end Mochi.Machine.Mread
