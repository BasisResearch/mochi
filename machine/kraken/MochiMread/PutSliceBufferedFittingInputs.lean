import MochiMread.PutSliceBufferedFillingSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The original stable region with the old pending prefix retained during a fitting copy. -/
def PutSlicePrefixOwned (owned : BitVec 64 → Prop) (base : Int64) (pending : ByteArray)
    (address : BitVec 64) : Prop :=
  owned address ∨ ∃ index : Nat, index<pending.size ∧
    address=(base+2119808).toBitVec+BitVec.ofNat 64 index

/-- The common physical input contract establishes every premise of the preceding published fitting-slice theorem. -/
theorem PutSliceBufferedInputs.fitting_inputs {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (fits : pending.size+data.regs.rcx.toNat≤65536) :
    PutSliceSmallInputs retained (PutSlicePrefixOwned owned base pending) data base stop bytes pending counter := by
  refine
    { code := inputs.code
      codeOwned := fun index bounded => Or.inl (inputs.codeOwned index bounded)
      source := inputs.source
      sourceOwned := fun index bounded => Or.inl (inputs.sourceOwned index bounded)
      countOwned := fun index bounded => Or.inl (inputs.countOwned index bounded)
      prefixOwned := fun index bounded => Or.inr ⟨index,bounded,rfl⟩
      stackOwned := inputs.stackOwned
      retainedOwned := fun address member => Or.inl (inputs.retainedOwned address member)
      separate := ?_
      bufferSeparate := inputs.bufferSeparate
      counterSeparate := inputs.counterSeparate
      counterDisjoint := ?_
      destinationDisjoint := ?_
      countDisjoint := inputs.countDisjoint
      slots := inputs.slots
      returnWord := inputs.returnWord
      counterWord := inputs.counterWord
      countWord := inputs.countWord
      prefixBytes := inputs.prefixBytes
      bufferMapped := inputs.bufferMapped
      sizeEq := inputs.sizeEq
      lengthAdmitted := inputs.lengthAdmitted
      offsetAdmitted := inputs.offsetAdmitted
      nonempty := inputs.nonempty
      small := inputs.small
      pendingBound := fits
      counterBound := inputs.counterBound
      outside := inputs.outside }
  · intro address member offset listed index bounded
    rcases member with stable | headBytes
    · exact inputs.separate address stable offset listed index bounded
    · obtain ⟨bufferIndex,inside,rfl⟩ := headBytes
      exact inputs.bufferSeparate bufferIndex (by omega) offset listed index bounded
  · intro address member slot bounded
    rcases member with stable | headBytes
    · exact inputs.counterDisjoint address stable slot bounded
    · obtain ⟨bufferIndex,inside,rfl⟩ := headBytes
      exact put_slice_counter_buffer_disjoint base bufferIndex slot (by omega) bounded
  · intro address member index bounded
    rcases member with stable | headBytes
    · exact inputs.destinationDisjoint address stable (pending.size+index) (by omega)
    · obtain ⟨bufferIndex,inside,rfl⟩ := headBytes
      exact offset_address_ne (base+2119808).toBitVec bufferIndex (pending.size+index)
        (by omega) (by omega) (by omega)

end Mochi.Machine.Mread
