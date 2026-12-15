import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native length comparison selects the direct-write path above 32767. -/
theorem put_slice_large_length_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+235≠stop ∧ base+242≠stop)
    (large : 32768≤data.regs.r9.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+664⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+235⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_zero_scalar_fetch_235 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_zero_scalar_fetch_242 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.r9.toBitVec-32767#64=0#64 ↔ data.regs.r9.toNat=32767 := by
    rw [bv_sub_zero_nat]
    rfl
  simp only [equal]
  have admitted : 32767≤data.regs.r9.toNat ∧ data.regs.r9.toNat≠32767 := by omega
  simp only [admitted,↓reduceIte,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
