import MochiMread.PutSliceFlushExit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real post-write conditional move selects the entire bounded remainder. -/
theorem put_slice_flush_tail_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[438,443,446,450] → base+Int64.ofNat offset≠stop)
    (bounded : data.regs.r9.toNat≤65536)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rcx := data.regs.r9} →
      runsWith execute stop post fuel ⟨current,base+304⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+438⟩ := by
  refine runsWith_reader_scalar_step executor (outside 438 (by decide))
    (put_slice_flush_scalar_fetch_438 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 443 (by decide))
    (put_slice_flush_scalar_fetch_443 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 446 (by decide))
    (put_slice_flush_scalar_fetch_446 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.r9.toBitVec-65536#64=0#64 ↔ data.regs.r9.toNat=65536 := by
    rw [bv_sub_zero_nat]
    rfl
  have selected : data.regs.r9.toNat<65536 ∨ data.regs.r9.toBitVec-65536#64=0#64 := by
    rw [equal]
    omega
  simp only [selected,↓reduceIte]
  refine runsWith_reader_scalar_step executor (outside 450 (by decide))
    (put_slice_flush_scalar_fetch_450 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

end Mochi.Machine.Mread
