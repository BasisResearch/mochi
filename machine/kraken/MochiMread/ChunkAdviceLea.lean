import MochiMread.ChunkFetch
import MochiMread.ChunkAdviceCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual RIP-relative LEA establishes the native opened-table address. -/
theorem put_slice_chunk_advice_lea_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+557≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbp := (base+2119584).toUInt64} → current.status=data.status →
      runsWith execute stop post fuel ⟨current,base+564⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+557⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_chunk_scalar_fetch_557 _ base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rw [put_slice_chunk_advice_opened_address base]
  · rfl

end Mochi.Machine.Mread
