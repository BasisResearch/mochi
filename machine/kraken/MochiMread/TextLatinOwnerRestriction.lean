import MochiMread.TextLatinInputTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

theorem TextLatinCursor.restrict {retained owned : BitVec 64 → Prop} {caller : MachineData}
    {base : Int64} {origin : UInt64} {bytes pending : ByteArray} {index : Nat}
    {state : WorldState ProcessWorld}
    (cursor : TextLatinCursor owned caller base origin bytes index pending state)
    (subset : ∀ address, retained address → owned address) :
    TextLatinCursor retained caller base origin bytes index pending state := by
  refine ⟨⟨cursor.frame.registers,?_⟩,cursor.source,cursor.ending,cursor.buffer,cursor.descriptor,
    cursor.pendingAt,cursor.countWord,cursor.slots,cursor.bound,cursor.live⟩
  exact fun address member => cursor.frame.memory address (subset address member)

theorem TextLatinCompleteResult.restrict {retained owned : BitVec 64 → Prop} {caller : MachineData}
    {base stop : Int64} {origin : UInt64} {bytes pending : ByteArray} {initial : OutputWorld}
    {savedRbx savedRbp : UInt64} {final : WorldState ProcessWorld}
    (result : TextLatinCompleteResult owned caller base stop origin bytes initial pending savedRbx savedRbp final)
    (subset : ∀ address, retained address → owned address) :
    TextLatinCompleteResult retained caller base stop origin bytes initial pending savedRbx savedRbp final := by
  rcases result with success | failed
  · obtain ⟨position,stderr,remaining,cursor,output⟩ := success
    exact Or.inl ⟨position,stderr,remaining,cursor.restrict subset,output⟩
  · exact Or.inr failed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinCursor.restrict
#print axioms Mochi.Machine.Mread.TextLatinCompleteResult.restrict
