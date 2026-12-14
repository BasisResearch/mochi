import MochiMread.StringSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The represented pending output and caller resources after an insertion. -/
structure StringPending (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (payload : ByteArray) (current : MachineData) : Prop where
  frame : StringFrame owned caller current
  bound : payload.size ≤ 65536
  count : Mem.loadInt current.dmem (base+2121616).toBitVec 8=some (payload.size : Int)
  readable : BytesAt current.dmem (base+2121648).toBitVec payload.toList
  mapped : ∀ index, index < 65536 → ∃ value : UInt8,
    current.dmem.get? ((base+2121648).toBitVec+BitVec.ofNat 64 index)=some value

/-- Read-only CPU and kernel blocks retain the complete pending-buffer interpretation. -/
theorem StringPending.readOnly {owned : BitVec 64 → Prop} {caller before after : MachineData}
    {base : Int64} {payload : ByteArray} (pending : StringPending owned caller base payload before)
    (frame : WordFrame before after) : StringPending owned caller base payload after := by
  refine ⟨pending.frame.readOnly frame,pending.bound,?_,?_,?_⟩
  · rw [frame.memory]
    exact pending.count
  · rw [frame.memory]
    exact pending.readable
  · rw [frame.memory]
    exact pending.mapped

/-- The exact native stores realize ByteArray.push and retain all future writable buffer slots. -/
theorem StringPending.inserted {owned : BitVec 64 → Prop} {caller before : MachineData}
    {base : Int64} {payload : ByteArray} {length : UInt64} {byte nextByte : UInt8}
    {after : MachineState}
    (frame : StringFrame owned caller before)
    (shortBuffer : length.toNat < 65536) (size : payload.size=length.toNat)
    (readable : BytesAt before.dmem (base+2121648).toBitVec payload.toList)
    (mapped : ∀ index, index < 65536 → ∃ value : UInt8,
      before.dmem.get? ((base+2121648).toBitVec+BitVec.ofNat 64 index)=some value)
    (inserted : StringInserted owned before base length byte nextByte after) :
    StringPending owned caller base (payload.push byte) after.data := by
  refine ⟨frame.inserted inserted,?_,?_,?_,?_⟩
  · simp only [ByteArray.size_push,size]
    omega
  · rw [inserted.1]
    simpa only [ByteArray.size_push,size] using put_string_count_word before.dmem base length byte shortBuffer
  · rw [inserted.1]
    exact put_string_append_array before.dmem base length payload byte shortBuffer size readable
  · rw [inserted.1]
    exact put_string_buffer_mapped before.dmem base length byte mapped

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.StringPending.readOnly
#print axioms Mochi.Machine.Mread.StringPending.inserted
