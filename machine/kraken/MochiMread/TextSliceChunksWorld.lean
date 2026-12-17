import MochiMread.TextSlicePositiveWorld
import MochiMread.ChunkOriginalComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem text_slice_chunks_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  text_advice_eventually _ _ (put_slice_chunks_original_complete_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

theorem text_slice_chunks_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_slice_chunks_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

theorem text_slice_chunks_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[95,117,509,593,653] → ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, (ChunkOriginalSliceResult retained data base stop bytes pending initial) final :=
  text_eventually_witness _ _ (text_slice_chunks_world retained owned data base stop bytes pending counter initial count inputs separate maps admission)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_chunks_world
#print axioms Mochi.Machine.Mread.text_slice_chunks_safe
#print axioms Mochi.Machine.Mread.text_slice_chunks_witness
