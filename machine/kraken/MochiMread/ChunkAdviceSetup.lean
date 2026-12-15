import MochiMread.ChunkFetch
import MochiMread.ChunkAdviceLea
import MochiMread.ChunkAdviceImmediate

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual table LEA and advice immediate retain the incoming comparison flag. -/
theorem put_slice_chunk_advice_setup_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+557≠stop ∧ base+564≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbp := (base+2119584).toUInt64,rdx := 4} →
      current.status=data.status → runsWith execute stop post fuel ⟨current,base+569⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+557⟩ := by
  apply put_slice_chunk_advice_lea_exec execute executor data base stop (fuel+1) post code outside.1
  intro addressed leaMemory leaVectors leaRegisters leaFlags
  apply put_slice_chunk_advice_immediate_exec execute executor addressed base stop fuel post
    (by simpa only [leaMemory] using code) outside.2
  intro prepared memory vectors registers flags
  apply resume
  · exact memory.trans leaMemory
  · exact vectors.trans leaVectors
  · rw [registers,leaRegisters]
  · exact flags.trans leaFlags

/-- The actual JE follows the preserved empty-table flag. -/
theorem put_slice_chunk_advice_empty_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+569≠stop)
    (resume : runsWith execute stop post fuel
      ⟨data,base+(if data.status.zf then 608 else 571)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+569⟩ := by
  refine runsWith_reader_scalar_step executor outside
    (put_slice_chunk_scalar_fetch_569 _ base code) ?_
  simp_mmap_at
  cases flag : data.status.zf
  all_goals simpa only [flag,Bool.false_eq_true,↓reduceIte,Effects.All,
    show (569+2 : Int64)=571 by rfl] using resume


end Mochi.Machine.Mread
