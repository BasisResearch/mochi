import MochiMread.ChunkAdviceBegin
import MochiMread.ChunkAdviceInvariant
import MochiMread.AdviceBounds

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The four actual entry instructions initialize a represented table, including its empty-table branch. -/
theorem put_slice_chunk_advice_begin_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count) (zero : data.regs.r10=0) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+(if count=0 then 608 else 571) ∧
        PutSliceChunkAdviceLoop data base 0 final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨data,base+549⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if UInt64.ofNat count=0 then 608 else 571
  have nativeCount := put_slice_advice_count_nat count maps.bounded
  have empty : UInt64.ofNat count=0 ↔ count=0 := by
    constructor
    · intro zero
      have exactNat := congrArg UInt64.toNat zero
      simpa only [nativeCount,show (0 : UInt64).toNat=0 by rfl] using exactNat
    · intro zero
      rw [zero]
      rfl
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧
    state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rbp := (base+2119584).toUInt64,rdx := 4}
  have native : runsWith (optionalCpuEngine errorCpu) (base+target) post 4
      ⟨data,base+549⟩ := by
    apply put_slice_chunk_advice_begin_exec (optionalCpuEngine errorCpu) error_scalar_executor
      data base (base+target) (UInt64.ofNat count) 0 post code
    · intro offset member
      have small : offset<571 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=608 ∨ target=571 := by
        dsimp [target]
        split <;> simp
      rcases possible with final | first
      · rw [final]
        exact relative_pc_ne base offset 608 (by omega) (by decide) (by omega)
      · rw [first]
        exact relative_pc_ne base offset 571 (by omega) (by decide) (by omega)
    · rw [nativeCount]
      exact maps.countWord
    · intro prepared memory vectors registers
      change runsWith (optionalCpuEngine errorCpu) (base+target) post 0 ⟨prepared,base+target⟩
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩

  have reached := advice_cpu_block_world (base+target) post 4 ⟨data,base+549⟩
    ⟨world,none⟩ rfl native
  apply eventually_weaken adviceMachine _ _ _ ?_ reached
  intro final result
  obtain ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩ := result
  refine ⟨?_,?_,sameWorld⟩
  · simpa only [target,empty] using position
  · constructor
    · refine ⟨memory,vectors,?_,?_,?_,?_,?_,?_⟩
      all_goals rw [registers]
    · rw [registers]
    · rw [registers]
    · rw [registers,zero]
      rfl

end Mochi.Machine.Mread
