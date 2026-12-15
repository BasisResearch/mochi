import MochiMread.PutSliceBufferedBounds

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual entry counter store retains selected original resources, native saved words and the entire mapped buffer. -/
theorem put_slice_buffered_counter_frame {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) (value : UInt64) :
    ∀ address, (PutSliceLoopOwned owned data address ∨
      ∃ index : Nat, index<65536 ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 index) →
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8 value.toBitVec.toInt).get? address=
        (putSlicePrologueData data).dmem.get? address := by
  intro address member
  apply Mem.get?_storeInt_of_ne
  intro index bounded
  rcases member with stableOrSaved | buffer
  · rcases stableOrSaved with stable | saved
    · exact inputs.counterDisjoint address stable index bounded
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate
        address ((base+2119552).toBitVec+BitVec.ofNat 64 index) saved
        (Or.inr (Or.inr ⟨index,bounded,rfl⟩))
  · obtain ⟨bufferIndex,inside,position⟩ := buffer
    rw [position]
    exact put_slice_counter_buffer_disjoint base bufferIndex index inside bounded

end Mochi.Machine.Mread
