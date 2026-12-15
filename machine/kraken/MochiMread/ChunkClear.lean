import MochiMread.ChunkFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native immediate store clears the actual pending-count word. -/
theorem put_slice_chunk_clear_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+464≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 0 →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+475⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+464⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_chunk_scalar_fetch_464 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+464#64+11#64+2119301#64=(base+2119776).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
