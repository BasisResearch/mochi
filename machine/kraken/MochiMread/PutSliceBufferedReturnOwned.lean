import MochiMread.PutSliceBufferedCopyResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Caller bytes, saved words, touched-counter bytes and actual epilogue code retained across the final count store. -/
def PutSliceReturnOwned (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (address : BitVec 64) : Prop :=
  PutSliceCopyOwned retained data base address ∨
    ∃ index : Nat, index<837 ∧ address=base.toBitVec+BitVec.ofNat 64 index

/-- The final native return resources are included in the byte loop's declared stable region. -/
theorem PutSliceBufferedInputs.return_owned_subset {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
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

/-- The actual pending-count store retains every byte needed by the native return and its code quote. -/
theorem PutSliceBufferedInputs.return_count_separate {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceReturnOwned retained data base address → ∀ index, index<8 →
      address≠(base+2119776).toBitVec+BitVec.ofNat 64 index := by
  intro address member slot inside
  rcases member with caller | code
  · exact inputs.return_count_disjoint address caller slot inside
  · obtain ⟨index,bounded,rfl⟩ := code
    exact put_slice_count_code_disjoint base index slot bounded inside

/-- Physical native return state for a void slice call with its represented pending output. -/
structure BufferedSliceReturn (retained : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (pending : ByteArray) (touched : Nat) (final : MachineState) : Prop where
  caller : ∃ value : UInt8, ByteReturn retained data value final
  vectors : final.data.zmms=data.zmms
  count : Mem.loadInt final.data.dmem (base+2119776).toBitVec 8=some (pending.size : Int)
  counterWord : Mem.loadInt final.data.dmem (base+2119552).toBitVec 8=some (touched : Int)
  buffer : BytesAt final.data.dmem (base+2119808).toBitVec pending.toList

end Mochi.Machine.Mread
