import MochiMread.TextEscapedPrepare
import MochiMmap.NearCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original E8 stores its linked397 return PC and transfers to the captured span function. -/
theorem text_escaped_call_exec (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+392≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨nearCallData data (base+397),base+Int64.ofInt (-1968)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+392⟩ := by
  have callCode : BytesAt data.dmem (base+392).toBitVec [0xe8,0xc3,0xf6,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerPutTextBytes [0xe8,0xc3,0xf6,0xff,0xff]
      392 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',
      show (392 : Int64).toBitVec=392#64 by rfl] using fragment
  have fetched := text_fill_fetch_392 _ base code
  have standard := rel32_call_fetchF (base+392) 0xc3 0xf6 0xff 0xff callCode
  refine near_call_continue (optionalCpuEngine textCpu) data (base+392)
    (base+Int64.ofInt (-1968)) stop 0xc3 0xf6 0xff 0xff old fuel post ?_ callCode ?_ outside slot ?_
  · rw [text_scalar_executor.scalar data (base+392) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (392+5 : Int64)=397 by rfl] using resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_call_exec
