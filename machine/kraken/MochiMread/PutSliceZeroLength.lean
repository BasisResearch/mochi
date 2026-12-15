import MochiMread.PutSliceZeroGlobals

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual length comparisons send an empty slice directly to the four-POP epilogue. -/
theorem put_slice_zero_length_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [235,242,248,251] → base+Int64.ofNat offset≠stop)
    (empty : data.regs.r9=0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+631⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+235⟩ := by
  refine runsWith_reader_scalar_step executor (outside 235 (by decide))
    (put_slice_zero_scalar_fetch_235 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 242 (by decide))
    (put_slice_zero_scalar_fetch_242 _ base code) ?_
  simp_mmap_at
  simp only [empty]
  refine runsWith_reader_scalar_step executor (outside 248 (by decide))
    (put_slice_zero_scalar_fetch_248 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 251 (by decide))
    (put_slice_zero_scalar_fetch_251 _ base code) ?_
  simp_mmap_at
  simp [empty,Effects.All]
  apply resume <;> rfl

end Mochi.Machine.Mread
