import MochiMread.TextLatinBoundGuard
import MochiMread.TextLatinFlushSteps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_pointer_load_exec (data : MachineData) (base stop : Int64)
    (pointer : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+186≠stop)
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := pointer} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+193⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+186⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_186 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+186#64+7#64+2113679#64=(base+2113872).toBitVec := by
    simp only [Int64.toBitVec_add,show (2113872 : Int64).toBitVec=2113872#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [pointerWord,Effects.All]
  have bits : BitVec.ofInt 64 (pointer.toNat : Int)=pointer.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

theorem text_latin_buffer_address_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+193≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := UInt64.ofBitVec (base+2118240).toBitVec} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+200⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+193⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_193 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+193)+Int64.ofNat 7)+2118040=base+2118240 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (193+7 : Int64)=200 by rfl]
  exact resume _ rfl rfl rfl

theorem text_latin_pointer_values_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+200≠stop ∧ base+205≠stop ∧ base+208≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdi := 1
        r8 := data.regs.r8+data.regs.rbp
        r9 := data.regs.r9+(data.regs.r8+data.regs.rbp)} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+211⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base+200⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_200 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.1 (text_fill_fetch_205 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2.2 (text_fill_fetch_208 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [UInt64.add_comm]

theorem text_latin_source_compare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+211≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.cf=decide (data.regs.r8.toNat<data.regs.r9.toNat) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+214⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+211⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_211 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_source_branch_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+214≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+(if data.status.cf then 216 else 267)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+214⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_214 data.dmem base code) ?_
  simp_mmap_at
  cases carry : data.status.cf <;>
    simp only [carry,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 2=(2 : Int64) by rfl,Int64.add_assoc,
      show (214+2 : Int64)=216 by rfl,show Int64.ofInt 267=(267 : Int64) by rfl] at resume ⊢
  all_goals exact resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_pointer_load_exec
#print axioms Mochi.Machine.Mread.text_latin_buffer_address_exec
#print axioms Mochi.Machine.Mread.text_latin_pointer_values_exec
#print axioms Mochi.Machine.Mread.text_latin_source_compare_exec
#print axioms Mochi.Machine.Mread.text_latin_source_branch_exec
