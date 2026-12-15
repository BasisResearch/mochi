import MochiMread.AdviceMapArgs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- RIP-relative address arithmetic for the actual table LEA. -/
theorem put_slice_advice_opened_address (base : Int64) :
    base.toUInt64+164+7+2119413=(base+2119584).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add,Int64.toBitVec_add,Int64.toBitVec_toUInt64,BitVec.add_assoc]
  rfl

/-- The actual XOR and count load establish the first-loop index and empty-table flag. -/
theorem put_slice_advice_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+153≠stop ∧ base+156≠stop)
    (word : Mem.loadInt data.dmem (base+2119560).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := 0} → current.status.zf=(count.toBitVec==0#64) →
      runsWith execute stop post fuel ⟨current,base+164⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+153⟩ := by
  refine runsWith_reader_scalar_step executor outside.1
    (put_slice_advice_scalar_fetch_153 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor outside.2
    (put_slice_advice_scalar_fetch_156 _ base code) ?_
  simp_mmap_at
  have nativeWord : Mem.loadInt data.dmem
      (base.toBitVec+156#64+8#64+2119396#64) 8=some (count.toNat : Int) := by
    simpa only [Int64.toBitVec_add,show (2119560 : Int64).toBitVec=2119560#64 by rfl,
      BitVec.add_assoc,show 156#64+(8#64+2119396#64)=2119560#64 by rfl] using word
  simp only [nativeWord,Effects.All]
  exact resume _ rfl rfl rfl (by simp)


end Mochi.Machine.Mread
