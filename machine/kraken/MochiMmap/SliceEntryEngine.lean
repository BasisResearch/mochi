import MochiMmap.SliceEntryLoaded
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_entry_no_vector : ∀ j : Fin sliceEntryBytes.length,
    sliceEntryBytes[j.val]! ≠ 0xc4 ∧ sliceEntryBytes[j.val]! ≠ 0xc5 ∧
    sliceEntryBytes[j.val]! ≠ 0x66 ∧
    (sliceEntryBytes[j.val]! = 0x0f → j.val+1 < sliceEntryBytes.length ∧
      sliceEntryBytes[j.val+1]! ≠ 0x11) := by decide

theorem slice_entry_scalar (d : MachineData) (base : Int64) (pc : Nat) (hp : pc < 55)
    (hc : BytesAt d.dmem base.toBitVec sliceEntryBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  have hi : pc < sliceEntryBytes.length := by simpa [sliceEntryBytes] using hp
  obtain ⟨h4,h5,h66,hsecond⟩ := slice_entry_no_vector ⟨pc,hi⟩
  simp only at h4 h5 h66 hsecond
  have hbyte : d.dmem.get? (base+.ofNat pc).toBitVec = some sliceEntryBytes[pc]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat] using hc pc hi
  apply stepLegacy_scalar_byte fetchF ⟨d,base+.ofNat pc⟩ (sliceEntryBytes[pc]!) hbyte h4 h5 h66
  intro h0f
  obtain ⟨hnext,h11⟩ := hsecond h0f
  refine ⟨sliceEntryBytes[pc+1]!,?_,h11⟩
  have hh := hc (pc+1) hnext
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat,
    BitVec.ofNat_add,BitVec.add_assoc] using hh


theorem model_entry_no_vector : ∀ j : Fin modelEntryBytes.length,
    modelEntryBytes[j.val]! ≠ 0xc4 ∧ modelEntryBytes[j.val]! ≠ 0xc5 ∧
    modelEntryBytes[j.val]! ≠ 0x66 ∧
    (modelEntryBytes[j.val]! = 0x0f → j.val+1 < modelEntryBytes.length ∧
      modelEntryBytes[j.val+1]! ≠ 0x11) := by decide

theorem model_entry_scalar (d : MachineData) (base : Int64) (pc : Nat) (hp : pc < 20)
    (hc : BytesAt d.dmem base.toBitVec modelEntryBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  have hi : pc < modelEntryBytes.length := by simpa [modelEntryBytes] using hp
  obtain ⟨h4,h5,h66,hsecond⟩ := model_entry_no_vector ⟨pc,hi⟩
  simp only at h4 h5 h66 hsecond
  have hbyte : d.dmem.get? (base+.ofNat pc).toBitVec = some modelEntryBytes[pc]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat] using hc pc hi
  apply stepLegacy_scalar_byte fetchF ⟨d,base+.ofNat pc⟩ (modelEntryBytes[pc]!) hbyte h4 h5 h66
  intro h0f
  obtain ⟨hnext,h11⟩ := hsecond h0f
  refine ⟨modelEntryBytes[pc+1]!,?_,h11⟩
  have hh := hc (pc+1) hnext
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat,
    BitVec.ofNat_add,BitVec.add_assoc] using hh


theorem slice_tail_scalar (d : MachineData) (pc : Int64) (a b c z : UInt8)
    (hc : BytesAt d.dmem pc.toBitVec [0xe9,a,b,c,z]) :
    stepLegacyVectorUsing fetchF ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩ := by
  have h0 : d.dmem.get? pc.toBitVec = some 0xe9 := by
    simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
  exact stepLegacy_nonprefix fetchF ⟨d,pc⟩ 0xe9 h0
    (by decide) (by decide) (by decide) (by decide)

end Mochi.Machine.Mmap
