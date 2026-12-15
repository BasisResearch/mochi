import MochiMread.TextLatinCapacity

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_size_load_exec (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+62≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := size} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+69⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+62⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_62 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+62#64+7#64+2113811#64=(base+2113880).toBitVec := by
    simp only [Int64.toBitVec_add,show (2113880 : Int64).toBitVec=2113880#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [sizeWord,Effects.All]
  have bits : BitVec.ofInt 64 (size.toNat : Int)=size.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

theorem text_latin_length_compare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+69≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.cf=decide (data.regs.rax.toNat<data.regs.r9.toNat) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+72⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+69⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_69 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_length_branch_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+72≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+(if data.status.cf then 442 else 78)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+72⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_72 data.dmem base code) ?_
  simp_mmap_at
  cases carry : data.status.cf <;>
    simp only [carry,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 6=(6 : Int64) by rfl,Int64.add_assoc,
      show (72+6 : Int64)=78 by rfl,show Int64.ofInt 442=(442 : Int64) by rfl] at resume ⊢
  all_goals exact resume

theorem text_latin_offset_load_exec (data : MachineData) (base stop : Int64)
    (offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+78≠stop)
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbp := offset} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+82⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+78⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_78 data.dmem base code) ?_
  simp_mmap_at
  simp only [BitVec.add_zero,offsetWord,Effects.All]
  have bits : BitVec.ofInt 64 (offset.toNat : Int)=offset.toBitVec := by simp
  rw [bits]
  apply resume
  all_goals rfl

theorem text_latin_remaining_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+82≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rax-data.regs.r9} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+85⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+82⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_82 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_offset_compare_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+85≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.cf=decide (data.regs.rax.toNat<data.regs.rbp.toNat) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+88⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+85⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_85 data.dmem base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

theorem text_latin_offset_branch_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+88≠stop)
    (resume : runsWith (optionalCpuEngine textCpu) stop post fuel
      ⟨data,base+(if data.status.cf then 442 else 94)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+88⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside (text_fill_fetch_88 data.dmem base code) ?_
  simp_mmap_at
  cases carry : data.status.cf <;>
    simp only [carry,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 6=(6 : Int64) by rfl,Int64.add_assoc,
      show (88+6 : Int64)=94 by rfl,show Int64.ofInt 442=(442 : Int64) by rfl] at resume ⊢
  all_goals exact resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_size_load_exec
#print axioms Mochi.Machine.Mread.text_latin_length_compare_exec
#print axioms Mochi.Machine.Mread.text_latin_length_branch_exec
#print axioms Mochi.Machine.Mread.text_latin_offset_load_exec
#print axioms Mochi.Machine.Mread.text_latin_remaining_exec
#print axioms Mochi.Machine.Mread.text_latin_offset_compare_exec
#print axioms Mochi.Machine.Mread.text_latin_offset_branch_exec
