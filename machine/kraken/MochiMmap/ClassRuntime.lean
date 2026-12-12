import MochiMmap.ByteReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The pinned Linux Lean ABI stores two callback pointers in a live,
aligned sixteen-byte external-class allocation. -/
structure ExternalClassMemory (mem : DataMem) (pointer finalizer foreach : UInt64) : Prop where
  nonnull : pointer ≠ 0
  aligned : pointer.toNat % 8 = 0
  bounds : pointer.toNat+16 ≤ 2^64
  finalizeWord : Mem.loadInt mem pointer.toBitVec 8 = some finalizer.toNat
  foreachWord : Mem.loadInt mem (pointer.toBitVec+8#64) 8 = some foreach.toNat

/-- Retaining all class bytes retains the ABI interpretation. -/
theorem ExternalClassMemory.frame {mem newer : DataMem} {pointer finalizer foreach : UInt64}
    (h : ExternalClassMemory mem pointer finalizer foreach)
    (hframe : ∀ j, j < 16 → newer.get? (pointer.toBitVec+BitVec.ofNat 64 j) =
      mem.get? (pointer.toBitVec+BitVec.ofNat 64 j)) :
    ExternalClassMemory newer pointer finalizer foreach := by
  refine ⟨h.nonnull,h.aligned,h.bounds,?_,?_⟩
  · rw [Mem.loadInt_congr (fun i hi => hframe i (by omega))]
    exact h.finalizeWord
  · have hbytes : ∀ i, i < 8 →
        newer.get? (pointer.toBitVec+8#64+BitVec.ofNat 64 i) =
          mem.get? (pointer.toBitVec+8#64+BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.ofNat_add,show BitVec.ofNat 64 8 = 8#64 by rfl,BitVec.add_assoc]
        using hframe (8+i) (by omega)
    rw [Mem.loadInt_congr hbytes]
    exact h.foreachWord

/-- A supplied successful registration returns a fresh live class with the
exact pointer arguments and the complete selected System V caller frame. -/
structure ClassAbiReturn (owned : BitVec 64 → Prop) (d : MachineData) (t : MachineState) : Prop where
  frame : ByteReturn owned d t.data.regs.rax.toUInt8 t
  klass : ExternalClassMemory t.data.dmem t.data.regs.rax d.regs.rdi d.regs.rsi
  fresh : ∀ p, owned p → ∀ j, j < 16 → p ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 j

/-- The standard Lean registry supplies finite successful registration,
class lifetime, fresh heap RAM and the pinned two-callback ABI. Executable
runtime code and complete aligned return-stack RAM are supplied resources. -/
def RegisterClassContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧ ClassAbiReturn owned d t)

end Mochi.Machine.Mmap
