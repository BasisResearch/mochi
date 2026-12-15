import MochiMread.PutSliceExtraCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Each fetched native prologue PUSH uses the established full-register stack semantics. -/
theorem put_slice_push_exec (data : MachineData) (base stop : Int64) (offset size : Nat)
    (source : Reg64) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (site : offset ∈ [0,2,4,5]) (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+Int64.ofNat offset≠stop)
    (fetched : fetchWith decodeErrorScalar data.dmem (base+Int64.ofNat offset)=some
      ⟨size,regular .W64 (.push (Operand.reg (.low source .W64)))⟩)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel
      ⟨pushedData data source,(base+Int64.ofNat offset)+Int64.ofNat size⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat offset⟩ := by
  exact push_continue _ (fetchWith decodeErrorScalar) data (base+Int64.ofNat offset) stop
    size fuel source old post (put_slice_extra_fallback data base offset site code)
    outside fetched slot resume

end Mochi.Machine.Mread
