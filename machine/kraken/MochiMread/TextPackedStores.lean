import MochiMread.TextPackedValues

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem text_packed_store_44_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+44≠stop)
    (writable : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.rsp.toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+48⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+44⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside
    (text_fill_fetch_44 data.dmem base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume
  all_goals rfl

theorem text_packed_store_48_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+48≠stop)
    (writable : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.rsp+8).toBitVec 8 data.regs.r9.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+53⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+48⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside
    (text_fill_fetch_48 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.rsp.toBitVec+8#64=(data.regs.rsp+8).toBitVec := rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
