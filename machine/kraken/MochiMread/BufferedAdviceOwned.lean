import MochiMread.BufferedAdviceInputs
import MochiMread.PutSliceBufferedReturnOwned

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem PutSliceAdvisedBufferedInputs.copy_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceCopyOwned owned data base address → ∀ index, index<65536 →
      address≠(base+2119808).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  rcases member with stableOrSaved | counterByte
  · rcases stableOrSaved with stable | saved
    · exact inputs.destinationDisjoint address stable index bounded
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
        (Or.inr (Or.inl ⟨index,bounded,rfl⟩))
  · obtain ⟨slot,inside,position⟩ := counterByte
    rw [position]
    exact (put_slice_counter_buffer_disjoint base index slot bounded inside).symm

theorem PutSliceAdvisedBufferedInputs.return_count_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceCopyOwned retained data base address → ∀ index, index<8 →
      address≠(base+2119776).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  rcases member with stableOrSaved | counterByte
  · rcases stableOrSaved with stable | saved
    · exact inputs.countDisjoint address stable index bounded
    · exact put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate address _ saved
        (Or.inl (inputs.countOwned index bounded))
  · obtain ⟨slot,inside,position⟩ := counterByte
    rw [position]
    exact (inputs.counterDisjoint _ (inputs.countOwned index bounded) slot inside).symm

theorem PutSliceAdvisedBufferedInputs.return_owned_subset {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceReturnOwned retained data base address → PutSliceCopyOwned owned data base address := by
  intro address member
  rcases member with caller | code
  · rcases caller with stableOrSaved | counterByte
    · rcases stableOrSaved with stable | saved
      · exact Or.inl (Or.inl (inputs.retainedOwned address stable))
      · exact Or.inl (Or.inr saved)
    · exact Or.inr counterByte
  · obtain ⟨index,bounded,rfl⟩ := code
    exact Or.inl (Or.inl (inputs.codeOwned index
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded)))

theorem PutSliceAdvisedBufferedInputs.return_count_separate {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceReturnOwned retained data base address → ∀ index, index<8 →
      address≠(base+2119776).toBitVec+BitVec.ofNat 64 index := by
  intro address member slot inside
  rcases member with caller | code
  · exact inputs.return_count_disjoint address caller slot inside
  · obtain ⟨index,bounded,rfl⟩ := code
    exact put_slice_count_code_disjoint base index slot bounded inside

end Mochi.Machine.Mread
