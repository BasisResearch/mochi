import MochiMread.TextLatinFromSpan

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- The body protects the retained bytes and the three actual words consumed by its epilogue. -/
def textSavedOwner (retained : BitVec 64 → Prop) (stack : UInt64) (address : BitVec 64) : Prop :=
  retained address ∨ ∃ position : Nat, position∈[16,24,32] ∧
    ∃ index : Nat, index<8 ∧ address=(stack+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index

theorem text_saved_owner_retained (retained : BitVec 64 → Prop) (stack : UInt64)
    (address : BitVec 64) (member : retained address) : textSavedOwner retained stack address :=
  Or.inl member

theorem text_saved_owner_word (retained : BitVec 64 → Prop) (stack : UInt64)
    (position : Nat) (listed : position∈[16,24,32]) (index : Nat) (inside : index<8) :
    textSavedOwner retained stack ((stack+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index) :=
  Or.inr ⟨position,listed,index,inside,rfl⟩

theorem text_saved_owner_separate (retained : BitVec 64 → Prop) (stack : UInt64)
    (target : BitVec 64) (width : Nat)
    (retainedSeparate : ∀ address, retained address → ∀ index, index<width →
      address≠target+BitVec.ofNat 64 index)
    (stackSeparate : ∀ position : Nat, position∈[16,24,32] → ∀ slot, slot<8 →
      ∀ index, index<width →
      (stack+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 slot≠target+BitVec.ofNat 64 index) :
    ∀ address, textSavedOwner retained stack address → ∀ index, index<width →
      address≠target+BitVec.ofNat 64 index := by
  intro address member index inside
  rcases member with kept | ⟨position,listed,slot,small,rfl⟩
  · exact retainedSeparate address kept index inside
  · exact stackSeparate position listed slot small index inside

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_saved_owner_retained
#print axioms Mochi.Machine.Mread.text_saved_owner_word
#print axioms Mochi.Machine.Mread.text_saved_owner_separate
