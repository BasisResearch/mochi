import MochiMread.ChunkFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted touched-byte guard selects advice or the continuing program counter. -/
theorem put_slice_chunk_counter_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+541≠stop ∧ base+547≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat≤262143 then 619 else 549)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+541⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_chunk_scalar_fetch_541 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_chunk_scalar_fetch_547 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rax.toBitVec-262143#64=0#64 ↔ data.regs.rax.toNat=262143 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : (data.regs.rax.toNat<262143 ∨ data.regs.rax.toBitVec-262143#64=0#64) ↔
      data.regs.rax.toNat≤262143 := by
    rw [equal]
    omega
  by_cases small : data.regs.rax.toNat≤262143
  all_goals
    simp only [guard,small,↓reduceIte,Effects.All]
    have next := resume
    simp only [small,↓reduceIte] at next
    apply next <;> rfl


end Mochi.Machine.Mread
