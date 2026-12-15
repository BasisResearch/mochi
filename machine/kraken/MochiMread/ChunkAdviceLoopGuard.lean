import MochiMread.ChunkFetch
import MochiMread.ChunkAdviceBegin

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual CMP and JB select another descriptor precisely when the cursor is below the count. -/
theorem put_slice_chunk_advice_loop_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+599≠stop ∧ base+606≠stop)
    (word : Mem.loadInt data.dmem (base+2119560).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r10.toNat<count.toNat then 576 else 608)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+599⟩ := by
  refine runsWith_reader_scalar_step executor outside.1
    (put_slice_chunk_scalar_fetch_599 _ base code) ?_
  simp_mmap_at
  have nativeWord : Mem.loadInt data.dmem
      (base.toBitVec+599#64+7#64+2118954#64) 8=some (count.toNat : Int) := by
    simpa only [Int64.toBitVec_add,show (2119560 : Int64).toBitVec=2119560#64 by rfl,
      BitVec.add_assoc,show 599#64+(7#64+2118954#64)=2119560#64 by rfl] using word
  simp only [nativeWord,Effects.All]
  refine runsWith_reader_scalar_step executor outside.2
    (put_slice_chunk_scalar_fetch_606 _ base code) ?_
  simp_mmap_at
  have countModulo : (count.toNat : Int)%(18446744073709551616 : Int)=(count.toNat : Int) := by
    apply Int.emod_eq_of_lt
    · omega
    · have bound := count.toNat_lt
      omega
  have nativeGuard : ((data.regs.r10.toNat : Int)<(count.toNat : Int)%(18446744073709551616 : Int)) ↔
      data.regs.r10.toNat<count.toNat := by
    rw [countModulo]
    omega
  simp only [nativeGuard]
  by_cases active : data.regs.r10.toNat<count.toNat
  all_goals
    simp only [active,↓reduceIte,Effects.All,show (606+2 : Int64)=608 by rfl]
    have next := resume
    simp only [active,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
