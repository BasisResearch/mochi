import MochiMmap.ExternalIOFinish
import MochiMmap.ConstructorFrames
import MochiMmap.U8Spec

namespace Mochi.Machine.Mmap

/-- A represented successful IO return supplies the existing accessor relation
when the logical snapshot and its physical descriptor length agree. Later
writes may change any memory outside the retained external/native/payload bytes. -/
theorem MappedIOObjectReturn.accessor_representation
    (owned : BitVec 64 → Prop) (before : DataMem) (caller : MachineData)
    (object classPointer map mapped size : UInt64) (bytes : ByteArray) (final : MachineState)
    (returned : MappedIOObjectReturn owned before caller object classPointer map mapped size
      (fun i => bytes[i.toNat]?.getD 0) final)
    (m : Mochi.Disk.Mmap) (snapshot : m.model=bytes)
    (length : size.toNat=bytes.size) (bounded : bytes.size < 2^63)
    (d : MachineData) (argument : d.regs.rdi=object)
    (externalBytes : ∀ i, i < 24 → d.dmem.get? (object.toBitVec+BitVec.ofNat 64 i)=
      final.data.dmem.get? (object.toBitVec+BitVec.ofNat 64 i))
    (nativeBytes : ∀ i, i < 32 → d.dmem.get? (map.toBitVec+BitVec.ofNat 64 i)=
      final.data.dmem.get? (map.toBitVec+BitVec.ofNat 64 i))
    (payloadBytes : ∀ i, i < size.toNat → 16 ≤ i →
      d.dmem.get? (mapped.toBitVec+BitVec.ofNat 64 i)=
        final.data.dmem.get? (mapped.toBitVec+BitVec.ofNat 64 i)) :
    Represents m d map mapped := by
  have stored := returned.mapping.frame_tail externalBytes nativeBytes payloadBytes
  have logicalSize : m.model.size.toUInt64=size := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofNat 64 m.model.size=size.toBitVec
    rw [snapshot,←length]
    exact BitVec.ofNat_toNat 64 size.toBitVec
  refine ⟨by simpa only [snapshot] using bounded,?_⟩
  change MapMemory d.dmem d.regs.rdi map mapped m.model.size.toUInt64
    (fun i => m.model[i.toNat]?.getD 0)
  rw [argument,logicalSize,snapshot]
  exact stored

end Mochi.Machine.Mmap

