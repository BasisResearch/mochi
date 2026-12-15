import MochiMread.BufferedAdviceOwned
import MochiMread.PutSliceBufferedFillingOwned

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192

/-- The first native copy can fill every remaining buffer byte while preserving all of the old pending prefix. -/
theorem PutSliceAdvisedBufferedInputs.filling_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    ∀ address, PutSliceFillingOwned owned data base pending.size address →
      ∀ index, index<65536-pending.size →
        address≠(base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index := by
  intro address member index bounded
  have capacity := inputs.pendingBound
  have position : (base+2119808).toBitVec+(UInt64.ofNat pending.size).toBitVec+BitVec.ofNat 64 index=
      (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
    change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [position]
  rcases member with stable | headBytes
  · exact inputs.copy_disjoint address stable (pending.size+index) (by omega)
  · obtain ⟨prefixIndex,inside,rfl⟩ := headBytes
    exact offset_address_ne (base+2119808).toBitVec prefixIndex (pending.size+index)
      (by omega) (by omega) (by omega)

end Mochi.Machine.Mread
