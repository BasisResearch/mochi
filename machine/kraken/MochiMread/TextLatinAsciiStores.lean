import MochiMread.TextLatinByteBranch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

theorem text_latin_ascii_count_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+247≠stop)
    (writable : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2118208).toBitVec 8 data.regs.rcx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+254⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+247⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_247 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+247#64+7#64+2117954#64=(base+2118208).toBitVec := by
    simp only [Int64.toBitVec_add,show (2118208 : Int64).toBitVec=2118208#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

theorem text_latin_ascii_byte_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+254≠stop)
    (writable : Mem.loadInt data.dmem (data.regs.r10+data.regs.rdx).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r10+data.regs.rdx).toBitVec 1
        (data.regs.rax.toBitVec.take 8).toInt → current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+254⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_254 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r10.toBitVec+data.regs.rdx.toBitVec=(data.regs.r10+data.regs.rdx).toBitVec := rfl
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
