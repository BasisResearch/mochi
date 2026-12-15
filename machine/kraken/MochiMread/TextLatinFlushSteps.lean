import MochiMread.TextLatinCapacityWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_wide_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : wideOutputMachine state post) : textMachine state post :=
  text_advice_step state post (advice_wide_step state post (wide_error_output_step state post completed))

theorem text_latin_flush_buffer_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+320≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2118240).toBitVec} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+327⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+320⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_320 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+320)+Int64.ofNat 7)+2117913=base+2118240 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (320+7 : Int64)=327 by rfl]
  exact resume _ rfl rfl rfl

theorem text_latin_flush_padding_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+327≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel ⟨data,base+336⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+327⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_327 data.dmem base code) ?_
  simp_mmap_at
  exact resume

theorem text_latin_flush_number_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+336≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+339⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+336⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_336 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
