import MochiMread.TextLatinContinuation

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_leading_store_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+286≠stop)
    (writable : Mem.loadInt data.dmem (data.regs.r10+data.regs.rdx).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r10+data.regs.rdx).toBitVec 1
        (data.regs.rax.toBitVec.take 8).toInt → current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+290⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+286⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_286 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r10.toBitVec+data.regs.rdx.toBitVec=(data.regs.r10+data.regs.rdx).toBitVec := rfl
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

theorem text_latin_reload_exec (data : MachineData) (base stop : Int64)
    (byte : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+290≠stop)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := byte.toUInt64} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+294⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+290⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_290 data.dmem base code) ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  have bits : BitVec.ofInt 8 (byte.toNat : Int)=byte.toBitVec := by simp
  rw [bits]
  exact resume _ rfl rfl rfl

theorem text_latin_extended_advance_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+294≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := data.regs.rdx+2} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+298⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+294⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_294 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [UInt64.add_comm]

theorem text_latin_extended_count_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+298≠stop)
    (writable : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2118208).toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+305⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+298⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_298 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+298#64+7#64+2117903#64=(base+2118208).toBitVec := by
    simp only [Int64.toBitVec_add,show (2118208 : Int64).toBitVec=2118208#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

theorem text_latin_continuation_store_exec (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+311≠stop)
    (writable : Mem.loadInt data.dmem (data.regs.r10+data.regs.rcx).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r10+data.regs.rcx).toBitVec 1
        (data.regs.rax.toBitVec.take 8).toInt → current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+315⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+311⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_311 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r10.toBitVec+data.regs.rcx.toBitVec=(data.regs.r10+data.regs.rcx).toBitVec := rfl
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

theorem text_latin_extended_back_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+315≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel ⟨data,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+315⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_315 data.dmem base code) ?_
  simp_mmap_at
  simpa only [Effects.All,show Int64.ofInt 258=(258 : Int64) by rfl] using resume

end Mochi.Machine.Mread
