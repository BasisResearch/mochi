import MochiMread.NumberSave

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

theorem put_number_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+229 ≠ stop ∧ base+232 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat then 251 else 234)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+229⟩ := by
  have zero : data.regs.rax.toBitVec=0#64 ↔ data.regs.rax.toNat=0 := by
    constructor
    · intro equality
      exact congrArg BitVec.toNat equality
    · intro equality
      exact BitVec.eq_of_toNat_eq equality
  have sign : data.regs.rax.toBitVec.msb=true ↔ 2^63 ≤ data.regs.rax.toNat := by
    simp only [BitVec.msb_eq_decide,show 64-1=63 by rfl,decide_eq_true_eq]
    rfl
  refine runsWith_reader_scalar_step executor outside.1 (put_number_original_fetch_229 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor outside.2 (put_number_original_fetch_232 data.dmem base code) ?_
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



theorem put_number_retry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [234,237,240] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 then 242 else 224)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+234⟩ := by
  refine runsWith_reader_scalar_step executor (outside 234 (by decide))
    (put_number_original_fetch_234 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 237 (by decide))
    (put_number_original_fetch_237 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 240 (by decide))
    (put_number_original_fetch_240 data.dmem base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.rax data.regs.rsi])



theorem put_number_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+224 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+227⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+224⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_224 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_response_exec
#print axioms Mochi.Machine.Mread.put_number_retry_exec
#print axioms Mochi.Machine.Mread.put_number_number_exec
