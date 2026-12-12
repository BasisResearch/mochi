import MochiMmap.LegacyVectorReject
import MochiMmap.SliceBodyFetch

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_prefix_no_vector : ∀ j : Fin sliceBodyPrefixBytes.length,
    sliceBodyPrefixBytes[j.val]! ≠ 0xc4 ∧ sliceBodyPrefixBytes[j.val]! ≠ 0xc5 ∧
    sliceBodyPrefixBytes[j.val]! ≠ 0x66 ∧
    (sliceBodyPrefixBytes[j.val]! = 0x0f → j.val+1 < sliceBodyPrefixBytes.length ∧
      sliceBodyPrefixBytes[j.val+1]! ≠ 0x11) := by decide

theorem slice_prefix_scalar (d : MachineData) (base : Int64) (pc : Nat) (hp : pc < 53)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  have hi : pc < sliceBodyPrefixBytes.length := by simpa [sliceBodyPrefixBytes] using hp
  obtain ⟨h4,h5,h66,hsecond⟩ := slice_prefix_no_vector ⟨pc,hi⟩
  simp only at h4 h5 h66 hsecond
  have hbyte : d.dmem.get? (base+.ofNat pc).toBitVec = some sliceBodyPrefixBytes[pc]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat] using hc pc hi
  apply stepLegacy_scalar_byte fetchF ⟨d,base+.ofNat pc⟩ (sliceBodyPrefixBytes[pc]!) hbyte h4 h5 h66
  intro h0f
  obtain ⟨hnext,h11⟩ := hsecond h0f
  refine ⟨sliceBodyPrefixBytes[pc+1]!,?_,h11⟩
  have hh := hc (pc+1) hnext
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat,
    BitVec.ofNat_add,BitVec.add_assoc] using hh

end Mochi.Machine.Mmap
