import MochiMmap.SlicePayloadPrepare
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_payload_prefix_no_vector : ∀ j : Fin slicePayloadPrefixBytes.length,
    slicePayloadPrefixBytes[j.val]! ≠ 0xc4 ∧ slicePayloadPrefixBytes[j.val]! ≠ 0xc5 ∧
    slicePayloadPrefixBytes[j.val]! ≠ 0x66 ∧ slicePayloadPrefixBytes[j.val]! ≠ 0x0f := by decide

theorem slice_payload_prefix_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hlo : 176 ≤ pc) (hhi : pc < 201)
    (hc : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  have hi : pc-176 < slicePayloadPrefixBytes.length := by
    simp only [slicePayloadPrefixBytes,List.length_cons,List.length_nil]
    omega
  obtain ⟨h4,h5,h66,h0f⟩ := slice_payload_prefix_no_vector ⟨pc-176,hi⟩
  simp only at h4 h5 h66 h0f
  have haddr : (base+176).toBitVec+BitVec.ofNat 64 (pc-176) = (base+.ofNat pc).toBitVec := by
    simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat]
    change base.toBitVec+BitVec.ofNat 64 176+BitVec.ofNat 64 (pc-176) = _
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2
    omega
  have hbyte : d.dmem.get? (base+.ofNat pc).toBitVec = some slicePayloadPrefixBytes[pc-176]! := by
    rw [←haddr]
    exact hc (pc-176) hi
  generalize hpc : base+.ofNat pc = actualPC at hbyte ⊢
  exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ (slicePayloadPrefixBytes[pc-176]!) hbyte h4 h5 h66 h0f

theorem slice_payload_reload_scalar (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+206⟩ = stepWith fetchF ⟨d,base+206⟩ := by
  have h0 : d.dmem.get? (base+206).toBitVec = some 0x48 := by
    simpa [slicePayloadReloadBytes] using hc 0 (by decide)
  generalize hpc : base+206 = actualPC at h0 ⊢
  exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 h0
    (by decide) (by decide) (by decide) (by decide)

end Mochi.Machine.Mmap
