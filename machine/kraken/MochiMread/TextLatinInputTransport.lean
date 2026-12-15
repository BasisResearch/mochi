import MochiMread.TextPackedLatinWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem TextLatinPrefixInputs.congr {before after : MachineData} {base : Int64}
    {size offset pointer counter : UInt64} {count : Nat}
    (inputs : TextLatinPrefixInputs before base size offset pointer counter count)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    TextLatinPrefixInputs after base size offset pointer counter count := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,inputs.admission⟩
  · simpa only [memory] using inputs.code
  · simpa only [memory] using inputs.sizeWord
  · simpa only [memory,registers] using inputs.offsetWord
  · simpa only [memory] using inputs.pointerWord
  · simpa only [memory] using inputs.counterWord
  · simpa only [registers] using inputs.lengthBound
  · simpa only [registers] using inputs.offsetBound
  · simpa only [memory,registers] using inputs.maps

theorem TextLatinStreamResources.congr {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {origin : UInt64} {bytes : ByteArray}
    (resources : TextLatinStreamResources owned before base origin bytes)
    (memory : after.dmem=before.dmem) : TextLatinStreamResources owned after base origin bytes := by
  refine ⟨?_,resources.codeOwned,?_,resources.sourceOwned,resources.sourceBound,
    resources.bufferSeparate,resources.countSeparate,resources.admission⟩
  · simpa only [memory] using resources.code
  · simpa only [memory] using resources.source

/-- Span resources depend on the represented memory and registers, allowing every native flag outcome. -/
theorem TextLatinSpanInputs.congr {owned : BitVec 64 → Prop} {before after : MachineData}
    {base stop : Int64} {size offset pointer counter : UInt64} {count : Nat}
    {bytes pending : ByteArray} {savedRbx savedRbp : UInt64}
    (inputs : TextLatinSpanInputs owned before base stop size offset pointer counter count bytes pending savedRbx savedRbp)
    (memory : after.dmem=before.dmem) (registers : after.regs=before.regs) :
    TextLatinSpanInputs owned after base stop size offset pointer counter count bytes pending savedRbx savedRbp := by
  refine ⟨inputs.prefixInputs.congr memory registers,inputs.resources.congr memory,?_,
    inputs.nonwrapping,inputs.separate,?_,?_,?_,inputs.bound,?_,?_,?_,?_,inputs.outside⟩
  · simpa only [registers] using inputs.length
  · simpa only [memory] using inputs.pendingAt
  · simpa only [memory] using inputs.countWord
  · simpa only [memory] using inputs.slots
  · simpa only [registers] using inputs.stackOwned
  · simpa only [memory,registers] using inputs.rbxWord
  · simpa only [memory,registers] using inputs.rbpWord
  · simpa only [memory,registers] using inputs.returnWord

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinPrefixInputs.congr
#print axioms Mochi.Machine.Mread.TextLatinStreamResources.congr
#print axioms Mochi.Machine.Mread.TextLatinSpanInputs.congr
