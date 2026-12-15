import MochiMread.PutSliceSmallChunk

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native XOR, destination LEA and padding enter the actual byte-copy loop at index zero. -/
theorem put_slice_small_copy_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [304,306,310] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0,rdi := data.regs.r10+data.regs.rdx} →
      runsWith execute stop post fuel ⟨current,base+320⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+304⟩ := by
  refine runsWith_reader_scalar_step executor (outside 304 (by decide))
    (put_slice_small_scalar_fetch_304 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 306 (by decide))
    (put_slice_small_scalar_fetch_306 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 310 (by decide))
    (put_slice_small_scalar_fetch_310 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

end Mochi.Machine.Mread
