import MochiMread.TextLatinInvariant

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_source_advance_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+258≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+262⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+258⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_258 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [UInt64.add_comm]

theorem text_latin_compare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+262≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.zf=(data.regs.r9.toBitVec-data.regs.r8.toBitVec==0#64) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+265⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+262⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_262 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_not_equal_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+265≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+(if data.status.zf then 267 else 216)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+265⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_265 data.dmem base code) ?_
  simp_mmap_at
  cases bit : data.status.zf <;>
    simp only [bit,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 2=(2 : Int64) by rfl,Int64.add_assoc,
      show (265+2 : Int64)=267 by rfl,show Int64.ofInt 216=(216 : Int64) by rfl] at resume ⊢
  all_goals exact resume

theorem text_latin_loop_guard_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+262≠stop ∧ base+265≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.r9.toBitVec-data.regs.r8.toBitVec==0#64 then 267 else 216)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+262⟩ := by
  refine text_latin_compare_exec data base stop (fuel+1) post code outside.1 ?_
  intro compared memory vectors registers zeroFlag
  have comparedCode : BytesAt compared.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  apply text_latin_not_equal_exec compared base stop fuel post comparedCode outside.2
  simpa only [zeroFlag] using resume compared memory vectors registers

theorem text_latin_loop_tail_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+258≠stop ∧ base+262≠stop ∧ base+265≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.r8+1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base+258⟩ := by
  refine text_latin_source_advance_exec data base stop (fuel+2) post code outside.1 ?_
  intro advanced memory vectors registers
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  refine text_latin_loop_guard_exec advanced base stop fuel post advancedCode outside.2 ?_
  intro current currentMemory currentVectors currentRegisters
  have continued := resume current (currentMemory.trans memory) (currentVectors.trans vectors)
    (currentRegisters.trans registers)
  simpa only [registers] using continued

end Mochi.Machine.Mread
