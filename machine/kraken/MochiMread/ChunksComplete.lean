import MochiMread.ChunksLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- The entire actual direct-chunk outer loop emits any represented positive source length and reaches its native epilogue or exact-prefix failure. -/
theorem put_slice_chunks_complete_world (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (count : Nat) (counter : UInt64)
    (resources : PutSliceChunksResources caller base payload count)
    (positive : 0<payload.size) (length : caller.regs.r9.toNat=payload.size)
    (counterBound : counter.toNat≤262143)
    (counterWord : Mem.loadInt caller.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)) :
    Eventually adviceMachine (PutSliceChunksResult caller base initial payload)
      ⟨⟨caller,base+475⟩,⟨initial,none⟩⟩ := by
  apply put_slice_chunks_loop_world caller base initial payload count resources payload.size 0 counter
    ⟨⟨caller,base+475⟩,⟨initial,none⟩⟩ positive
  refine ⟨rfl,PutSliceChunkMemory.refl _ _,rfl,rfl,rfl,rfl,length,?_,?_,counterBound,counterWord,rfl,?_,rfl⟩
  · simp only [BitVec.add_zero]
  · omega
  · simp only [List.take_zero,List.append_nil]

/-- Every prefix of every complete direct-chunk outer loop is safe. -/
theorem put_slice_chunks_complete_safe (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (count : Nat) (counter : UInt64)
    (resources : PutSliceChunksResources caller base payload count)
    (positive : 0<payload.size) (length : caller.regs.r9.toNat=payload.size)
    (counterBound : counter.toNat≤262143)
    (counterWord : Mem.loadInt caller.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)) :
    ∀ steps, safePrefix adviceMachine (PutSliceChunksResult caller base initial payload)
      steps ⟨⟨caller,base+475⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunks_complete_world caller base initial payload count counter resources positive length counterBound counterWord)

/-- Complete native repeated-chunk output has an inhabited physical return boundary or exact-prefix failure. -/
theorem put_slice_chunks_complete_witness (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (count : Nat) (counter : UInt64)
    (resources : PutSliceChunksResources caller base payload count)
    (positive : 0<payload.size) (length : caller.regs.r9.toNat=payload.size)
    (counterBound : counter.toNat≤262143)
    (counterWord : Mem.loadInt caller.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)) :
    ∃ final, PutSliceChunksResult caller base initial payload final :=
  advice_eventually_witness _ _ (put_slice_chunks_complete_world caller base initial payload count counter resources positive length counterBound counterWord)

end Mochi.Machine.Mread
