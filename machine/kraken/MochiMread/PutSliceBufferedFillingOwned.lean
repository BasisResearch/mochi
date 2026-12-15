import MochiMread.PutSliceBufferedFillFinish
import MochiMmap.HeaderMeta

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The first copy retains the old pending prefix along with its source, code, saved words and touched counter. -/
def PutSliceFillingOwned (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (pending : Nat) (address : BitVec 64) : Prop :=
  PutSliceCopyOwned owned data base address ∨
    ∃ index : Nat, index<pending ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 index

/-- The first native copy can fill every remaining buffer byte while preserving all of the old pending prefix. -/
theorem PutSliceBufferedInputs.filling_disjoint {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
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

/-- The actual first-copy RAM frame retains the complete represented old pending output. -/
theorem put_slice_filling_prefix_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) (before after : DataMem)
    (frame : ∀ address, PutSliceFillingOwned owned data base pending.size address →
      after.get? address=before.get? address)
    (headBytes : BytesAt before (base+2119808).toBitVec pending.toList) :
    BytesAt after (base+2119808).toBitVec pending.toList := by
  apply bytesAt_frame frame _ headBytes
  intro index bounded
  exact Or.inr ⟨index,by simpa only [Mochi.Impl.BA.length_toList] using bounded,rfl⟩

end Mochi.Machine.Mread
