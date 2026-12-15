import MochiMread.TextRawGlobals

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

theorem text_raw_pop_435_exec (data : MachineData) (base stop : Int64)
    (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+435≠stop)
    (slot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨poppedData data .rbx (BitVec.ofInt 64 saved),base+436⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+435⟩ := by
  have actual : optionalCpuEngine textCpu ⟨data,base+435⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base+435⟩ := by
    rw [text_stack_cpu_435 data base code]
    simp only [stepWith,text_native_error_fetch_435 data.dmem base code]
  exact pop_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar) data
    (base+435) stop 1 fuel .rbx saved post actual outside
    (text_native_error_fetch_435 data.dmem base code) slot (by
      simpa only [show Int64.ofNat 1=(1 : Int64) by rfl,Int64.add_assoc,
        show (435+1 : Int64)=436 by rfl] using resume)

theorem text_raw_pop_436_exec (data : MachineData) (base stop : Int64)
    (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+436≠stop)
    (slot : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some saved)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨poppedData data .rbp (BitVec.ofInt 64 saved),base+437⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+436⟩ := by
  have actual : optionalCpuEngine textCpu ⟨data,base+436⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base+436⟩ := by
    rw [text_stack_cpu_436 data base code]
    simp only [stepWith,text_native_error_fetch_436 data.dmem base code]
  exact pop_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar) data
    (base+436) stop 1 fuel .rbp saved post actual outside
    (text_native_error_fetch_436 data.dmem base code) slot (by
      simpa only [show Int64.ofNat 1=(1 : Int64) by rfl,Int64.add_assoc,
        show (436+1 : Int64)=437 by rfl] using resume)

theorem text_raw_tail_jump_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+437≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+Int64.ofInt (-1568)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+437⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside
    (text_fill_fetch_437 data.dmem base code) ?_
  simp_mmap_at
  exact resume

theorem text_raw_restore_prepare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+428≠stop ∧ base+432≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsp := data.regs.rsp+16,rcx := data.regs.r9} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+435⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+428⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1
    (text_fill_fetch_428 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2
    (text_fill_fetch_432 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · simp [UInt64.add_comm,BitVec.add_comm]

end Mochi.Machine.Mread
