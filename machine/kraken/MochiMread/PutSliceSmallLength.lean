import MochiMread.PutSliceSmallTick

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real small-length guard selects its buffered path for every admitted positive length. -/
theorem put_slice_small_length_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [235,242,248,251] → base+Int64.ofNat offset≠stop)
    (bounded : data.regs.r9.toNat≤32767) (positive : data.regs.r9≠0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+257⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+235⟩ := by
  refine runsWith_reader_scalar_step executor (outside 235 (by decide))
    (put_slice_zero_scalar_fetch_235 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 242 (by decide))
    (put_slice_zero_scalar_fetch_242 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.r9.toBitVec-32767#64=0#64 ↔ data.regs.r9.toNat=32767 := by
    rw [bv_sub_zero_nat]
    rfl
  simp only [equal]
  have admitted : ¬(32767≤data.regs.r9.toNat ∧ data.regs.r9.toNat≠32767) := by omega
  simp only [admitted,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 248 (by decide))
    (put_slice_zero_scalar_fetch_248 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 251 (by decide))
    (put_slice_zero_scalar_fetch_251 _ base code) ?_
  simp_mmap_at
  have nonzero : data.regs.r9.toBitVec≠0#64 := by
    intro zero
    apply positive
    exact UInt64.toBitVec_inj.mp zero
  simp only [BitVec.and_self,nonzero,↓reduceIte,Effects.All]
  apply resume <;> rfl

end Mochi.Machine.Mread
