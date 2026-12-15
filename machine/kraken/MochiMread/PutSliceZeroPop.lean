import MochiMread.PutSliceZeroExtraCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Each actual epilogue POP uses the established complete-word stack semantics. -/
theorem put_slice_zero_pop_exec (data : MachineData) (base stop : Int64) (offset size : Nat)
    (destination : Reg64) (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (site : offset ∈ [631,632,633,635]) (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+Int64.ofNat offset≠stop)
    (fetched : fetchWith decodeErrorScalar data.dmem (base+Int64.ofNat offset)=some
      ⟨size,regular .W64 (.pop (reg destination .W64))⟩)
    (slot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (resume : runsWith (optionalCpuEngine errorCpu) stop post fuel
      ⟨poppedData data destination (BitVec.ofInt 64 saved),(base+Int64.ofNat offset)+Int64.ofNat size⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat offset⟩ := by
  exact pop_continue _ (fetchWith decodeErrorScalar) data (base+Int64.ofNat offset) stop
    size fuel destination saved post (put_slice_zero_extra_fallback data base offset site code)
    outside fetched slot resume

end Mochi.Machine.Mread
