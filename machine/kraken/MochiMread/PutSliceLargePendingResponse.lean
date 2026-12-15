import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual signed-result guard selects the inline retry or exit_group(3) path. -/
theorem put_slice_large_pending_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+709 ≠ stop ∧ base+712 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat then 714 else 696)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+709⟩ := by
  have zero : data.regs.rax.toBitVec=0#64 ↔ data.regs.rax.toNat=0 := by
    constructor
    · intro equality
      exact congrArg BitVec.toNat equality
    · intro equality
      exact BitVec.eq_of_toNat_eq equality
  have sign : data.regs.rax.toBitVec.msb=true ↔ 2^63 ≤ data.regs.rax.toNat := by
    simp only [BitVec.msb_eq_decide,show 64-1=63 by rfl,decide_eq_true_eq]
    rfl
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_large_scalar_fetch_709 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_large_scalar_fetch_712 data.dmem base code) ?_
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

end Mochi.Machine.Mread
