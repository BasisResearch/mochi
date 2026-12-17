import MochiMread.TextEscapedAllRefines
import MochiMmap.NearCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The actual rejected-source E8 stores its linked447 return PC and transfers to the captured damaged handler. -/
theorem text_damage_call_exec (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+442≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨nearCallData data (base+447),base+Int64.ofInt (-2672)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+442⟩ := by
  have callCode : BytesAt data.dmem (base+442).toBitVec [0xe8,0xd1,0xf3,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerPutTextBytes [0xe8,0xd1,0xf3,0xff,0xff]
      442 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',
      show (442 : Int64).toBitVec=442#64 by rfl] using fragment
  have fetched := text_fill_fetch_442 _ base code
  have standard := rel32_call_fetchF (base+442) 0xd1 0xf3 0xff 0xff callCode
  refine near_call_continue (optionalCpuEngine textCpu) data (base+442)
    (base+Int64.ofInt (-2672)) stop 0xd1 0xf3 0xff 0xff old fuel post ?_ callCode ?_ outside slot ?_
  · rw [text_scalar_executor.scalar data (base+442) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (442+5 : Int64)=447 by rfl] using resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_damage_call_exec
