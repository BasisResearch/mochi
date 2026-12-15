import MochiMread.TextLatinInvariant

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_stack_release_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+267≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsp := data.regs.rsp+16} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+271⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+267⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_267 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [UInt64.add_comm]

theorem text_latin_pop_271_exec (data : MachineData) (base stop : Int64)
    (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+271≠stop)
    (slot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨poppedData data .rbx (BitVec.ofInt 64 saved),base+272⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+271⟩ := by
  have actual : optionalCpuEngine textCpu ⟨data,base+271⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base+271⟩ := by
    rw [text_stack_cpu_271 data base code]
    simp only [stepWith,text_native_error_fetch_271 data.dmem base code]
  exact pop_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar) data
    (base+271) stop 1 fuel .rbx saved post actual outside
    (text_native_error_fetch_271 data.dmem base code) slot (by
      simpa only [show Int64.ofNat 1=(1 : Int64) by rfl,Int64.add_assoc,
        show (271+1 : Int64)=272 by rfl] using resume)

theorem text_latin_pop_272_exec (data : MachineData) (base stop : Int64)
    (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+272≠stop)
    (slot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨poppedData data .rbp (BitVec.ofInt 64 saved),base+273⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+272⟩ := by
  have actual : optionalCpuEngine textCpu ⟨data,base+272⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base+272⟩ := by
    rw [text_stack_cpu_272 data base code]
    simp only [stepWith,text_native_error_fetch_272 data.dmem base code]
  exact pop_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar) data
    (base+272) stop 1 fuel .rbp saved post actual outside
    (text_native_error_fetch_272 data.dmem base code) slot (by
      simpa only [show Int64.ofNat 1=(1 : Int64) by rfl,Int64.add_assoc,
        show (272+1 : Int64)=273 by rfl] using resume)

theorem text_latin_ret_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+273≠stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsp := data.regs.rsp+8} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,stop⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+273⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_273 data.dmem base code) ?_
  simp_mmap_at
  simp only [returnWord,Effects.All,Int64.ofInt_toInt]
  apply resume
  all_goals simp [UInt64.add_comm]

end Mochi.Machine.Mread
