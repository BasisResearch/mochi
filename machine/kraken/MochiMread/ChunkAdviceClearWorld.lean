import MochiMread.ChunkAdviceClear

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual final immediate store resets the touched counter and reaches the native length guard. -/
theorem put_slice_chunk_advice_clear_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (writable : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some old) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+619 ∧
        (final.cpu.data.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 0 ∧
          final.cpu.data.zmms=data.zmms ∧ final.cpu.data.regs=data.regs) ∧
        final.world=⟨world,none⟩)
      ⟨⟨data,base+608⟩,⟨world,none⟩⟩ := by
  let post := fun state : MachineState =>
    state.data.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 0 ∧
      state.data.zmms=data.zmms ∧ state.data.regs=data.regs
  apply advice_cpu_block_world (base+619) post 1 ⟨data,base+608⟩ ⟨world,none⟩ rfl
  apply put_slice_chunk_advice_clear_exec (optionalCpuEngine errorCpu) error_scalar_executor
    data base (base+619) old 0 post code
    (relative_pc_ne base 608 619 (by decide) (by decide) (by decide)) writable
  intro cleared memory vectors registers
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers⟩

end Mochi.Machine.Mread
