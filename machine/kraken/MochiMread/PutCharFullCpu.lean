import MochiMread.PutCharShortWorld
import MochiMmap.Lea

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real TEST/JLE sends zero and negative write results to the failure path. -/
theorem put_char_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : base+69 ≠ stop ∧ base+72 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat then 99 else 74)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+69⟩ := by
  have zero : data.regs.rax.toBitVec=0#64 ↔ data.regs.rax.toNat=0 := by
    constructor
    · intro equality
      exact congrArg BitVec.toNat equality
    · intro equality
      exact BitVec.eq_of_toNat_eq equality
  have sign : data.regs.rax.toBitVec.msb=true ↔ 2^63 ≤ data.regs.rax.toNat := by
    simp only [BitVec.msb_eq_decide,show 64-1=63 by rfl,decide_eq_true_eq]
    rfl
  refine runsWith_reader_scalar_step executor outside.1 (put_char_fetch_69 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor outside.2 (put_char_fetch_72 data.dmem base code) ?_
  simp_mmap_at
  by_cases noBytes : data.regs.rax.toNat=0
  · have bits := zero.mpr noBytes
    simp only [bits,BitVec.msb_zero,show (0#64==0#64)=true by rfl,↓reduceIte,Effects.All]
    have next := resume
    simp only [noBytes,true_or,↓reduceIte] at next
    exact next _ rfl rfl rfl
  · have nonzero : data.regs.rax.toBitVec ≠ 0#64 := by intro equal; exact noBytes (zero.mp equal)
    by_cases negative : 2^63 ≤ data.regs.rax.toNat
    · have msb := sign.mpr negative
      simp [nonzero,msb,Effects.All]
      have next := resume
      simp only [negative,or_true,↓reduceIte] at next
      exact next _ rfl rfl rfl
    · have msb : data.regs.rax.toBitVec.msb=false := by
        cases observed : data.regs.rax.toBitVec.msb
        · rfl
        · exact False.elim (negative (sign.mp observed))
      simp [nonzero,msb,Effects.All]
      have next := resume
      simp only [noBytes,negative,false_or,↓reduceIte] at next
      exact next _ rfl rfl rfl


/-- Three real retry instructions advance the pointer and dispatch the remaining count. -/
theorem put_char_retry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [74,77,80] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 then 82 else 64)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+74⟩ := by
  refine runsWith_reader_scalar_step executor (outside 74 (by decide))
    (put_char_fetch_74 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 77 (by decide))
    (put_char_fetch_77 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 80 (by decide))
    (put_char_fetch_80 data.dmem base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.rax data.regs.rsi])


/-- The real write-number move prepares the next syscall. -/
theorem put_char_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+64 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+67⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+64⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_64 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- Four actual instructions supply the descriptor, pointer and write number. -/
theorem put_char_full_write_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [55,60,63,64] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 1,rdi := 1,rsi := data.regs.r8} →
      runsWith execute stop post fuel ⟨current,base+67⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+55⟩ := by
  refine runsWith_reader_scalar_step executor (outside 55 (by decide))
    (put_char_fetch_55 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 60 (by decide))
    (put_char_fetch_60 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 63 (by decide))
    (put_char_fetch_63 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 64 (by decide))
    (put_char_fetch_64 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- The full-buffer path computes the exact same output-buffer pointer. -/
theorem put_char_full_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) (outside : base+48 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := UInt64.ofBitVec (base+2121216).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+55⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+48⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_char_fetch_48 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+48)+Int64.ofNat 7)+2121161=base+2121216 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (48+7 : Int64)=55 by rfl]
  exact resume _ rfl rfl rfl

/-- The four real error-path instructions supply exit_group(3). -/
theorem put_char_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [99,101,106,111] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 231,rdi := 3,rsi := 0,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+114⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+99⟩ := by
  refine runsWith_reader_scalar_step executor (outside 99 (by decide))
    (put_char_fetch_99 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 101 (by decide))
    (put_char_fetch_101 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 106 (by decide))
    (put_char_fetch_106 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 111 (by decide))
    (put_char_fetch_111 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread.Syscall
