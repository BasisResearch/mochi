import MochiMmap.SliceCopyFetch
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_copy_no_vector : ∀ j : Fin sliceCopyLoopBytes.length,
    sliceCopyLoopBytes[j.val]! ≠ 0xc4 ∧ sliceCopyLoopBytes[j.val]! ≠ 0xc5 ∧
    sliceCopyLoopBytes[j.val]! ≠ 0x66 ∧
    (sliceCopyLoopBytes[j.val]! = 0x0f → j.val+1 < sliceCopyLoopBytes.length ∧
      sliceCopyLoopBytes[j.val+1]! ≠ 0x11) := by decide

theorem slice_copy_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hlo : 128 ≤ pc) (hhi : pc < 156)
    (hc : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  have hi : pc-128 < sliceCopyLoopBytes.length := by
    simp only [sliceCopyLoopBytes,List.length_cons,List.length_nil]
    omega
  obtain ⟨h4,h5,h66,hsecond⟩ := slice_copy_no_vector ⟨pc-128,hi⟩
  simp only at h4 h5 h66 hsecond
  have haddr : (base+128).toBitVec+BitVec.ofNat 64 (pc-128) = (base+.ofNat pc).toBitVec := by
    simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat]
    change base.toBitVec+BitVec.ofNat 64 128+BitVec.ofNat 64 (pc-128) = _
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2
    omega
  have hbyte : d.dmem.get? (base+.ofNat pc).toBitVec = some sliceCopyLoopBytes[pc-128]! := by
    rw [←haddr]
    exact hc (pc-128) hi
  apply stepLegacy_scalar_byte fetchF ⟨d,base+.ofNat pc⟩ (sliceCopyLoopBytes[pc-128]!) hbyte h4 h5 h66
  intro h0f
  obtain ⟨hnext,h11⟩ := hsecond h0f
  refine ⟨sliceCopyLoopBytes[pc-128+1]!,?_,h11⟩
  have hh := hc (pc-128+1) hnext
  simpa only [BitVec.ofNat_add,←BitVec.add_assoc,haddr] using hh

end Mochi.Machine.Mmap
