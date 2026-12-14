import MochiMread.NumberOutputStart

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

variable {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
  {caller entered before after : MachineData} {base stop : Int64} {payload : ByteArray} {text : List UInt8}

/-- The actual indexed LEA starts the descending traversal at precisely the final generated digit. -/
theorem NumberOutputStarted.sourcePointer
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before after base payload.size.toUInt64) :
    after.regs.r8.toBitVec=numberScratch caller+BitVec.ofNat 64 (text.length-1) := by
  have last := generated.lastIndex
  simp only [List.length_reverse] at last
  have index : before.regs.rcx.toNat=text.length-1 := by omega
  have bits : before.regs.rcx.toBitVec=BitVec.ofNat 64 (text.length-1) := by rw [←index]; simp
  simp only [started.registers]
  rw [number_indexed_scratch,generated.scratchBase resources entry,bits]

/-- The sentinel-relative pointer distance is exactly the complete original byte count. -/
theorem NumberOutputStarted.sourcePosition
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before after base payload.size.toUInt64) :
    after.regs.r8.toBitVec=after.regs.r10.toBitVec+BitVec.ofNat 64 text.length := by
  have positive := generated.nonempty
  simp only [List.length_reverse] at positive
  rw [started.sourcePointer resources entry generated,←generated.scratchBase resources entry,
    ←number_sentinel_successor before.regs.rsp]
  simp only [started.registers]
  have length : text.length=(text.length-1)+1 := by omega
  have encoded := congrArg (BitVec.ofNat 64) length
  simp only [BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 by rfl] at encoded
  rw [encoded]
  simp only [show BitVec.ofNat 64 1=1#64 by rfl,BitVec.add_assoc]
  rw [BitVec.add_comm 1#64 (BitVec.ofNat 64 (text.length-1))]

/-- Each byte read by the descending loop is owned by the actual twenty-byte scratch region. -/
theorem NumberOutputStarted.sourceOwned
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before after base payload.size.toUInt64) :
    ∀ index, index < text.length → outputOwned (after.regs.r8.toBitVec-BitVec.ofNat 64 index) := by
  intro index bounded
  have size := generated.bounded
  simp only [List.length_reverse] at size
  rw [started.sourcePointer resources entry generated,number_reverse_address _ _ _ size bounded]
  exact resources.scratchOutput (text.length-1-index) (by omega)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberOutputStarted.sourcePointer
#print axioms Mochi.Machine.Mread.NumberOutputStarted.sourcePosition
#print axioms Mochi.Machine.Mread.NumberOutputStarted.sourceOwned
