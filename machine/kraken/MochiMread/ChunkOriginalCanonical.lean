import MochiMread.ChunkOriginalComplete
import MochiMread.AdviceAdmission

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Canonical code and legal hardware mode derive every write, advice and exit admission for the whole original chunked call. -/
theorem put_slice_chunks_original_canonical_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    Eventually adviceMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  apply put_slice_chunks_original_complete_world retained owned data base stop bytes pending counter initial count
    inputs separate maps
  intro current output offset listed
  exact put_slice_canonical_admission current base offset output config mode user (by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    omega) target

/-- Every whole original chunked-call prefix is safe under the derived hardware entry domain. -/
theorem put_slice_chunks_original_canonical_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∀ steps, safePrefix adviceMachine (ChunkOriginalSliceResult retained data base stop bytes pending initial)
      steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunks_original_canonical_world retained owned data base stop bytes pending counter initial count inputs separate maps config mode user target)

/-- The whole original chunked result is inhabited under canonical code and legal hardware mode. -/
theorem put_slice_chunks_original_canonical_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceChunkOriginalInputs retained owned data base stop bytes pending counter)
    (separate : PutSliceSourceCountSeparate data base bytes)
    (maps : ∀ value : Int, PutSliceAdviceMaps
      (Mem.storeInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119776).toBitVec 8 0)
        (base+2119552).toBitVec 8 value) base count)
    (config : Config)
    (mode : config.longMode=true ∧ config.cs64=true ∧ config.syscallEnabled=true ∧
      config.userCPL=3 ∧ config.cetDisabled=true ∧ config.fredDisabled=true)
    (user : 0≤base.toInt ∧ base.toInt+839<2^47)
    (target : config.lstar.toNat<2^47 ∨ 2^64-2^47≤config.lstar.toNat) :
    ∃ final, ChunkOriginalSliceResult retained data base stop bytes pending initial final :=
  advice_eventually_witness _ _ (put_slice_chunks_original_canonical_world retained owned data base stop bytes pending counter initial count inputs separate maps config mode user target)

end Mochi.Machine.Mread
