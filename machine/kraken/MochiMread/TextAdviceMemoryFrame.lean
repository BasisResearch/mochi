import MochiMread.TextStoreFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The existing opened-table representation transfers through a selected-byte frame at every actual read. -/
theorem text_advice_maps_memory_frame (owned : BitVec 64 → Prop) (before after : DataMem)
    (base : Int64) (count : Nat) (maps : TextAdviceMaps before base count)
    (frame : ∀ address, owned address → after.get? address=before.get? address)
    (countOwned : ∀ index, index<8 → owned ((base+2117992).toBitVec+BitVec.ofNat 64 index))
    (tableOwned : ∀ entry, entry<count → ∀ index, index<8 →
      owned ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64+BitVec.ofNat 64 index))
    (descriptorOwned : ∀ entry, entry<count → ∀ descriptor : UInt64,
      Mem.loadInt before ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64) 8=
        some (descriptor.toNat : Int) → ∀ index, index<16 →
          owned (descriptor.toBitVec+BitVec.ofNat 64 index)) :
    TextAdviceMaps after base count := by
  refine ⟨maps.bounded,?_,?_⟩
  · rw [text_advice_count_shift,loadInt_frame _ 8 frame countOwned]
    exact text_advice_count_word before base count maps
  · intro entry inside
    obtain ⟨descriptor,address,length,slot,pointer,size⟩ := text_advice_descriptors before base count maps entry inside
    rw [text_advice_opened_shift]
    refine ⟨descriptor,address,length,?_,?_,?_⟩
    · rw [loadInt_frame _ 8 frame (tableOwned entry inside)]
      exact slot
    · rw [loadInt_frame _ 8 frame (by
        intro index small
        exact descriptorOwned entry inside descriptor slot index (by omega))]
      exact pointer
    · rw [loadInt_frame _ 8 frame (by
        intro index small
        have kept := descriptorOwned entry inside descriptor slot (8+index) (by omega)
        simpa only [BitVec.ofNat_add,show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_assoc] using kept)]
      exact size

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_advice_maps_memory_frame
