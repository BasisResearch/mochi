import MochiMread.TextEscapedRawPrefix

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The original slice resources transfer across selected heap equality and represented argument equality. -/
theorem PutSliceAdvisedBufferedInputs.heapFrame {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceAdvisedBufferedInputs retained owned before base stop bytes pending counter)
    (frame : ∀ address, PutSlicePreOwned owned base address → after.dmem.get? address=before.dmem.get? address)
    (stack : after.regs.rsp=before.regs.rsp) (pointer : after.regs.rdi=before.regs.rdi)
    (size : after.regs.rsi=before.regs.rsi) (offset : after.regs.rdx=before.regs.rdx)
    (length : after.regs.rcx=before.regs.rcx) (slots : PutSliceStackWords after 4) :
    PutSliceAdvisedBufferedInputs retained owned after base stop bytes pending counter := by
  have stable : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address :=
    fun address member => frame address (Or.inl member)
  have buffer : ∀ index, index<65536 →
      after.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=
        before.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index) :=
    fun index inside => frame _ (Or.inr (Or.inl ⟨index,inside,rfl⟩))
  constructor
  case code =>
    exact bytesAt_frame stable inputs.codeOwned inputs.code
  case codeOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.codeOwned
  case source =>
    rw [pointer]
    exact bytesAt_frame stable (by
      intro index inside
      exact inputs.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)) inputs.source
  case sourceOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.sourceOwned
  case countOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.countOwned
  case stackOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.stackOwned
  case retainedOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.retainedOwned
  case separate =>
    simpa only [stack,pointer,size,offset,length] using inputs.separate
  case bufferSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.bufferSeparate
  case counterSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterSeparate
  case counterDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterDisjoint
  case destinationDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.destinationDisjoint
  case countDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.countDisjoint
  case slots =>
    exact slots
  case returnWord =>
    rw [stack,loadInt_frame _ 8 stable (fun index inside => inputs.retainedOwned _ (inputs.stackOwned index inside))]
    exact inputs.returnWord
  case counterWord =>
    rw [loadInt_frame _ 8 frame (fun index inside => Or.inr (Or.inr ⟨index,inside,rfl⟩))]
    exact inputs.counterWord
  case countWord =>
    rw [loadInt_frame _ 8 stable inputs.countOwned]
    exact inputs.countWord
  case prefixBytes =>
    intro index inside
    have small : index<65536 := by
      have bound : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
      have full := inputs.pendingBound
      omega
    exact (buffer index small).trans (inputs.prefixBytes index inside)
  case bufferMapped =>
    intro index inside
    rw [buffer index inside]
    exact inputs.bufferMapped index inside
  case sizeEq =>
    simpa only [stack,pointer,size,offset,length] using inputs.sizeEq
  case lengthAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.lengthAdmitted
  case offsetAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.offsetAdmitted
  case nonempty =>
    simpa only [stack,pointer,size,offset,length] using inputs.nonempty
  case small =>
    simpa only [stack,pointer,size,offset,length] using inputs.small
  case pendingBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.pendingBound
  case counterInitialBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterInitialBound
  case outside =>
    simpa only [stack,pointer,size,offset,length] using inputs.outside

/-- The original slice resources transfer across selected heap equality and represented argument equality. -/
theorem PutSliceAdvisedLargeInputs.heapFrame {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceAdvisedLargeInputs retained owned before base stop bytes pending counter)
    (frame : ∀ address, PutSlicePreOwned owned base address → after.dmem.get? address=before.dmem.get? address)
    (stack : after.regs.rsp=before.regs.rsp) (pointer : after.regs.rdi=before.regs.rdi)
    (size : after.regs.rsi=before.regs.rsi) (offset : after.regs.rdx=before.regs.rdx)
    (length : after.regs.rcx=before.regs.rcx) (slots : PutSliceStackWords after 4) :
    PutSliceAdvisedLargeInputs retained owned after base stop bytes pending counter := by
  have stable : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address :=
    fun address member => frame address (Or.inl member)
  have buffer : ∀ index, index<65536 →
      after.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=
        before.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index) :=
    fun index inside => frame _ (Or.inr (Or.inl ⟨index,inside,rfl⟩))
  constructor
  case code =>
    exact bytesAt_frame stable inputs.codeOwned inputs.code
  case codeOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.codeOwned
  case source =>
    rw [pointer]
    exact bytesAt_frame stable (by
      intro index inside
      exact inputs.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)) inputs.source
  case sourceOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.sourceOwned
  case countOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.countOwned
  case stackOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.stackOwned
  case retainedOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.retainedOwned
  case separate =>
    simpa only [stack,pointer,size,offset,length] using inputs.separate
  case bufferSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.bufferSeparate
  case counterSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterSeparate
  case counterDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterDisjoint
  case destinationDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.destinationDisjoint
  case countDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.countDisjoint
  case slots =>
    exact slots
  case returnWord =>
    rw [stack,loadInt_frame _ 8 stable (fun index inside => inputs.retainedOwned _ (inputs.stackOwned index inside))]
    exact inputs.returnWord
  case counterWord =>
    rw [loadInt_frame _ 8 frame (fun index inside => Or.inr (Or.inr ⟨index,inside,rfl⟩))]
    exact inputs.counterWord
  case countWord =>
    rw [loadInt_frame _ 8 stable inputs.countOwned]
    exact inputs.countWord
  case prefixBytes =>
    intro index inside
    have small : index<65536 := by
      have bound : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
      have full := inputs.pendingBound
      omega
    exact (buffer index small).trans (inputs.prefixBytes index inside)
  case bufferMapped =>
    intro index inside
    rw [buffer index inside]
    exact inputs.bufferMapped index inside
  case sizeEq =>
    simpa only [stack,pointer,size,offset,length] using inputs.sizeEq
  case lengthAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.lengthAdmitted
  case offsetAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.offsetAdmitted
  case nonempty =>
    simpa only [stack,pointer,size,offset,length] using inputs.nonempty
  case small =>
    simpa only [stack,pointer,size,offset,length] using inputs.small
  case large =>
    simpa only [stack,pointer,size,offset,length] using inputs.large
  case pendingBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.pendingBound
  case counterInitialBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterInitialBound
  case outside =>
    simpa only [stack,pointer,size,offset,length] using inputs.outside

/-- The original slice resources transfer across selected heap equality and represented argument equality. -/
theorem PutSliceChunkOriginalInputs.heapFrame {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceChunkOriginalInputs retained owned before base stop bytes pending counter)
    (frame : ∀ address, PutSlicePreOwned owned base address → after.dmem.get? address=before.dmem.get? address)
    (stack : after.regs.rsp=before.regs.rsp) (pointer : after.regs.rdi=before.regs.rdi)
    (size : after.regs.rsi=before.regs.rsi) (offset : after.regs.rdx=before.regs.rdx)
    (length : after.regs.rcx=before.regs.rcx) (slots : PutSliceStackWords after 4) :
    PutSliceChunkOriginalInputs retained owned after base stop bytes pending counter := by
  have stable : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address :=
    fun address member => frame address (Or.inl member)
  have buffer : ∀ index, index<65536 →
      after.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index)=
        before.dmem.get? ((base+2119808).toBitVec+BitVec.ofNat 64 index) :=
    fun index inside => frame _ (Or.inr (Or.inl ⟨index,inside,rfl⟩))
  constructor
  case code =>
    exact bytesAt_frame stable inputs.codeOwned inputs.code
  case codeOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.codeOwned
  case source =>
    rw [pointer]
    exact bytesAt_frame stable (by
      intro index inside
      exact inputs.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)) inputs.source
  case sourceOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.sourceOwned
  case countOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.countOwned
  case stackOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.stackOwned
  case retainedOwned =>
    simpa only [stack,pointer,size,offset,length] using inputs.retainedOwned
  case separate =>
    simpa only [stack,pointer,size,offset,length] using inputs.separate
  case bufferSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.bufferSeparate
  case counterSeparate =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterSeparate
  case counterDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterDisjoint
  case countDisjoint =>
    simpa only [stack,pointer,size,offset,length] using inputs.countDisjoint
  case slots =>
    exact slots
  case returnWord =>
    rw [stack,loadInt_frame _ 8 stable (fun index inside => inputs.retainedOwned _ (inputs.stackOwned index inside))]
    exact inputs.returnWord
  case counterWord =>
    rw [loadInt_frame _ 8 frame (fun index inside => Or.inr (Or.inr ⟨index,inside,rfl⟩))]
    exact inputs.counterWord
  case countWord =>
    rw [loadInt_frame _ 8 stable inputs.countOwned]
    exact inputs.countWord
  case prefixBytes =>
    intro index inside
    have small : index<65536 := by
      have bound : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
      have full := inputs.pendingBound
      omega
    exact (buffer index small).trans (inputs.prefixBytes index inside)
  case sizeEq =>
    simpa only [stack,pointer,size,offset,length] using inputs.sizeEq
  case lengthAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.lengthAdmitted
  case offsetAdmitted =>
    simpa only [stack,pointer,size,offset,length] using inputs.offsetAdmitted
  case large =>
    simpa only [stack,pointer,size,offset,length] using inputs.large
  case pendingBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.pendingBound
  case counterInitialBound =>
    simpa only [stack,pointer,size,offset,length] using inputs.counterInitialBound
  case outside =>
    simpa only [stack,pointer,size,offset,length] using inputs.outside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.heapFrame
#print axioms Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.heapFrame
#print axioms Mochi.Machine.Mread.PutSliceChunkOriginalInputs.heapFrame
