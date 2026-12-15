import MochiMread.PutSliceZeroEpilogue

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Empty output executes its actual LEA and large-write guard while preserving the native caller frame. -/
theorem put_slice_zero_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [30,34,41] → base+Int64.ofNat offset≠stop)
    (empty : data.regs.rcx=0) (copiedEmpty : data.regs.r9=0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem →
      WordFrame {data with dmem := current.dmem} current →
      current.regs.rcx=0 → current.regs.r9=0 →
      runsWith execute stop post fuel ⟨current,base+128⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor (outside 30 (by decide))
    (put_slice_zero_scalar_fetch_30 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 34 (by decide))
    (put_slice_zero_scalar_fetch_34 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 41 (by decide))
    (put_slice_zero_scalar_fetch_41 _ base code) ?_
  simp_mmap_at
  simp [empty,Effects.All]
  apply resume
  · rfl
  · constructor <;> rfl
  · rfl
  · exact copiedEmpty

/-- The unchanged Lean guarded action writes no bytes for an admitted empty slice. -/
theorem put_slice_zero_spec (bytes output : ByteArray) (offset : Nat) (bounded : offset≤bytes.size) :
    (Mochi.Disk.R2.Read.putSlice bytes offset 0).run output=(Except.ok (),output) := by
  simp [Mochi.Disk.R2.Read.putSlice,Mochi.Disk.R2.Read.put,
    show ¬offset>bytes.size by omega]
  rfl

end Mochi.Machine.Mread
