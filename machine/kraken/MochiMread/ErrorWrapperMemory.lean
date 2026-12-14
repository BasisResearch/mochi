import MochiMread.ErrorFlatReads

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Both actual wrapper CALLs write only their two native return words. -/
theorem damaged_die3_memory (data : MachineData) (base : Int64) :
    (damagedDie3Data data base).dmem=
      Mem.storeInt
        (Mem.storeInt data.dmem (data.regs.rsp.toBitVec-8#64) 8 (base+19).toBitVec.toInt)
        (data.regs.rsp.toBitVec-16#64) 8 ((base+Int64.ofInt (-16))+9).toBitVec.toInt := by
  simp only [damagedDie3Data,nearCallData,eqCallData,Int64.sub_add_cancel,
    (error_prologue_stack_addresses data.regs.rsp).1]

/-- All selected initial RAM disjoint from both return words survives the native wrappers. -/
theorem damaged_die3_memory_frame (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i) :
    ∀ p, owned p → (damagedDie3Data data base).dmem.get? p=data.dmem.get? p := by
  intro p member
  rw [damaged_die3_memory]
  rw [Mem.get?_storeInt_of_ne _ _ p 8 _ (separate p member 16 (by decide)),
    Mem.get?_storeInt_of_ne _ _ p 8 _ (separate p member 8 (by decide))]

end Mochi.Machine.Mread
