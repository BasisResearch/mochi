import MochiMread.TextSliceZeroWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem PutSliceAdvisedBufferedInputs.congr {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceAdvisedBufferedInputs retained owned before base stop bytes pending counter)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    PutSliceAdvisedBufferedInputs retained owned after base stop bytes pending counter := by
  constructor
  case code => simpa only [PutSliceStackWords,memory,registers] using inputs.code
  case codeOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.codeOwned
  case source => simpa only [PutSliceStackWords,memory,registers] using inputs.source
  case sourceOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.sourceOwned
  case countOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.countOwned
  case stackOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.stackOwned
  case retainedOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.retainedOwned
  case separate => simpa only [PutSliceStackWords,memory,registers] using inputs.separate
  case bufferSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.bufferSeparate
  case counterSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.counterSeparate
  case counterDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.counterDisjoint
  case destinationDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.destinationDisjoint
  case countDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.countDisjoint
  case slots => simpa only [PutSliceStackWords,memory,registers] using inputs.slots
  case returnWord => simpa only [PutSliceStackWords,memory,registers] using inputs.returnWord
  case counterWord => simpa only [PutSliceStackWords,memory,registers] using inputs.counterWord
  case countWord => simpa only [PutSliceStackWords,memory,registers] using inputs.countWord
  case prefixBytes => simpa only [PutSliceStackWords,memory,registers] using inputs.prefixBytes
  case bufferMapped => simpa only [PutSliceStackWords,memory,registers] using inputs.bufferMapped
  case sizeEq => simpa only [PutSliceStackWords,memory,registers] using inputs.sizeEq
  case lengthAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.lengthAdmitted
  case offsetAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.offsetAdmitted
  case nonempty => simpa only [PutSliceStackWords,memory,registers] using inputs.nonempty
  case small => simpa only [PutSliceStackWords,memory,registers] using inputs.small
  case pendingBound => simpa only [PutSliceStackWords,memory,registers] using inputs.pendingBound
  case counterInitialBound => simpa only [PutSliceStackWords,memory,registers] using inputs.counterInitialBound
  case outside => simpa only [PutSliceStackWords,memory,registers] using inputs.outside

theorem PutSliceAdvisedLargeInputs.congr {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceAdvisedLargeInputs retained owned before base stop bytes pending counter)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    PutSliceAdvisedLargeInputs retained owned after base stop bytes pending counter := by
  constructor
  case code => simpa only [PutSliceStackWords,memory,registers] using inputs.code
  case codeOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.codeOwned
  case source => simpa only [PutSliceStackWords,memory,registers] using inputs.source
  case sourceOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.sourceOwned
  case countOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.countOwned
  case stackOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.stackOwned
  case retainedOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.retainedOwned
  case separate => simpa only [PutSliceStackWords,memory,registers] using inputs.separate
  case bufferSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.bufferSeparate
  case counterSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.counterSeparate
  case counterDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.counterDisjoint
  case destinationDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.destinationDisjoint
  case countDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.countDisjoint
  case slots => simpa only [PutSliceStackWords,memory,registers] using inputs.slots
  case returnWord => simpa only [PutSliceStackWords,memory,registers] using inputs.returnWord
  case counterWord => simpa only [PutSliceStackWords,memory,registers] using inputs.counterWord
  case countWord => simpa only [PutSliceStackWords,memory,registers] using inputs.countWord
  case prefixBytes => simpa only [PutSliceStackWords,memory,registers] using inputs.prefixBytes
  case bufferMapped => simpa only [PutSliceStackWords,memory,registers] using inputs.bufferMapped
  case sizeEq => simpa only [PutSliceStackWords,memory,registers] using inputs.sizeEq
  case lengthAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.lengthAdmitted
  case offsetAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.offsetAdmitted
  case nonempty => simpa only [PutSliceStackWords,memory,registers] using inputs.nonempty
  case small => simpa only [PutSliceStackWords,memory,registers] using inputs.small
  case large => simpa only [PutSliceStackWords,memory,registers] using inputs.large
  case pendingBound => simpa only [PutSliceStackWords,memory,registers] using inputs.pendingBound
  case counterInitialBound => simpa only [PutSliceStackWords,memory,registers] using inputs.counterInitialBound
  case outside => simpa only [PutSliceStackWords,memory,registers] using inputs.outside

theorem PutSliceChunkOriginalInputs.congr {retained owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {bytes pending : ByteArray} {counter : UInt64}
    (inputs : PutSliceChunkOriginalInputs retained owned before base stop bytes pending counter)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    PutSliceChunkOriginalInputs retained owned after base stop bytes pending counter := by
  constructor
  case code => simpa only [PutSliceStackWords,memory,registers] using inputs.code
  case codeOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.codeOwned
  case source => simpa only [PutSliceStackWords,memory,registers] using inputs.source
  case sourceOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.sourceOwned
  case countOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.countOwned
  case stackOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.stackOwned
  case retainedOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.retainedOwned
  case separate => simpa only [PutSliceStackWords,memory,registers] using inputs.separate
  case bufferSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.bufferSeparate
  case counterSeparate => simpa only [PutSliceStackWords,memory,registers] using inputs.counterSeparate
  case counterDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.counterDisjoint
  case countDisjoint => simpa only [PutSliceStackWords,memory,registers] using inputs.countDisjoint
  case slots => simpa only [PutSliceStackWords,memory,registers] using inputs.slots
  case returnWord => simpa only [PutSliceStackWords,memory,registers] using inputs.returnWord
  case counterWord => simpa only [PutSliceStackWords,memory,registers] using inputs.counterWord
  case countWord => simpa only [PutSliceStackWords,memory,registers] using inputs.countWord
  case prefixBytes => simpa only [PutSliceStackWords,memory,registers] using inputs.prefixBytes
  case sizeEq => simpa only [PutSliceStackWords,memory,registers] using inputs.sizeEq
  case lengthAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.lengthAdmitted
  case offsetAdmitted => simpa only [PutSliceStackWords,memory,registers] using inputs.offsetAdmitted
  case large => simpa only [PutSliceStackWords,memory,registers] using inputs.large
  case pendingBound => simpa only [PutSliceStackWords,memory,registers] using inputs.pendingBound
  case counterInitialBound => simpa only [PutSliceStackWords,memory,registers] using inputs.counterInitialBound
  case outside => simpa only [PutSliceStackWords,memory,registers] using inputs.outside

theorem PutSliceZeroInputs.congr {owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {counter : UInt64} (inputs : PutSliceZeroInputs owned before base stop counter)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    PutSliceZeroInputs owned after base stop counter := by
  constructor
  case code => simpa only [PutSliceStackWords,memory,registers] using inputs.code
  case codeOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.codeOwned
  case counterOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.counterOwned
  case stackOwned => simpa only [PutSliceStackWords,memory,registers] using inputs.stackOwned
  case separate => simpa only [PutSliceStackWords,memory,registers] using inputs.separate
  case slots => simpa only [PutSliceStackWords,memory,registers] using inputs.slots
  case returnWord => simpa only [PutSliceStackWords,memory,registers] using inputs.returnWord
  case counterWord => simpa only [PutSliceStackWords,memory,registers] using inputs.counterWord
  case counterBound => simpa only [PutSliceStackWords,memory,registers] using inputs.counterBound
  case empty => simpa only [PutSliceStackWords,memory,registers] using inputs.empty
  case offsetBound => simpa only [PutSliceStackWords,memory,registers] using inputs.offsetBound
  case outside => simpa only [PutSliceStackWords,memory,registers] using inputs.outside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.PutSliceAdvisedBufferedInputs.congr
#print axioms Mochi.Machine.Mread.PutSliceAdvisedLargeInputs.congr
#print axioms Mochi.Machine.Mread.PutSliceChunkOriginalInputs.congr
#print axioms Mochi.Machine.Mread.PutSliceZeroInputs.congr
