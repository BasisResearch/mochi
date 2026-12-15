import MochiMread.TextLatinReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_count_load_exec (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+216≠stop)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := length} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+223⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+216⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_216 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+216#64+7#64+2117985#64=(base+2118208).toBitVec := by
    simp only [Int64.toBitVec_add,show (2118208 : Int64).toBitVec=2118208#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [countWord,Effects.All]
  have bits : BitVec.ofInt 64 (length.toNat : Int)=length.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

theorem text_latin_count_values_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+223≠stop ∧ base+227≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdx+2,rcx := data.regs.rdx+1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+231⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+223⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_223 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step text_scalar_executor outside.2 (text_fill_fetch_227 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals simp [UInt64.add_comm]

theorem text_latin_capacity_compare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+231≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.cf=decide (data.regs.rax.toNat<65536) →
      current.status.zf=(data.regs.rax.toBitVec-65536#64==0#64) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+237⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+231⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_231 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_capacity_branch_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+237≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+(if data.status.cf || data.status.zf then 239 else 320)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+237⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_237 data.dmem base code) ?_
  simp_mmap_at
  cases carry : data.status.cf <;> cases zero : data.status.zf <;>
    simp only [carry,zero,Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 2=(2 : Int64) by rfl,Int64.add_assoc,
      show (237+2 : Int64)=239 by rfl,show Int64.ofInt 320=(320 : Int64) by rfl] at resume ⊢
  all_goals exact resume

theorem text_latin_capacity_flags (value : UInt64) :
    (decide (value.toNat<65536) || (value.toBitVec-65536#64==0#64))=decide (value.toNat≤65536) := by
  by_cases smaller : value.toNat<65536
  · simp only [smaller,decide_true,Bool.true_or,show value.toNat≤65536 by omega]
  · by_cases exactSize : value.toNat=65536
    · have word : value=(65536 : UInt64) := UInt64.toNat_inj.mp exactSize
      rw [word]
      decide
    · have nonzero : value.toBitVec-65536#64≠0#64 := by
        intro equal
        have restored := congrArg (fun bits => bits+65536#64) equal
        simp only [BitVec.sub_add_cancel,BitVec.zero_add] at restored
        have natural := congrArg BitVec.toNat restored
        apply exactSize
        simpa only [UInt64.toNat_toBitVec,show (65536#64).toNat=65536 by rfl] using natural
      simp [smaller,nonzero,show ¬value.toNat≤65536 by omega]

end Mochi.Machine.Mread
