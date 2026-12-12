import MochiMmap.SliceSetup
import MochiMmap.DoublePrefix

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_vex_setup_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [90,93,95,98,103,106,117])
    (hc : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 90).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 90).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 0 (by decide)
    generalize hpc : base+.ofNat 90 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 3 = (base+.ofNat 93).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 93).toBitVec = some 0x74 := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 3 (by decide)
    generalize hpc : base+.ofNat 93 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x74 h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 5 = (base+.ofNat 95).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 95).toBitVec = some 0xf := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 5 (by decide)
    have haddr1 : (base+90).toBitVec+BitVec.ofNat 64 6 = (base+.ofNat 95).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 95).toBitVec+1#64) = some 0xb6 := by
      rw [←haddr1]
      simpa [sliceVexSetupBytes] using hc 6 (by decide)
    generalize hpc : base+.ofNat 95 = actualPC at h0 h1 ⊢
    exact stepLegacy_scalar_byte fetchF ⟨d,actualPC⟩ 0xf h0 (by decide) (by decide) (by decide)
      (fun _ => ⟨0xb6,h1,by decide⟩)
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 8 = (base+.ofNat 98).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 98).toBitVec = some 0x4b := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 8 (by decide)
    generalize hpc : base+.ofNat 98 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x4b h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 13 = (base+.ofNat 103).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 103).toBitVec = some 0xf := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 13 (by decide)
    have haddr1 : (base+90).toBitVec+BitVec.ofNat 64 14 = (base+.ofNat 103).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 103).toBitVec+1#64) = some 0x1f := by
      rw [←haddr1]
      simpa [sliceVexSetupBytes] using hc 14 (by decide)
    generalize hpc : base+.ofNat 103 = actualPC at h0 h1 ⊢
    exact stepLegacy_scalar_byte fetchF ⟨d,actualPC⟩ 0xf h0 (by decide) (by decide) (by decide)
      (fun _ => ⟨0x1f,h1,by decide⟩)
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 16 = (base+.ofNat 106).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 106).toBitVec = some 0x66 := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 16 (by decide)
    have haddr1 : (base+90).toBitVec+BitVec.ofNat 64 17 = (base+.ofNat 106).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 106).toBitVec+1#64) = some 0x66 := by
      rw [←haddr1]
      simpa [sliceVexSetupBytes] using hc 17 (by decide)
    generalize hpc : base+.ofNat 106 = actualPC at h0 h1 ⊢
    exact stepMixed_double66 ⟨d,actualPC⟩ h0 h1
  · subst pc
    have haddr : (base+90).toBitVec+BitVec.ofNat 64 27 = (base+.ofNat 117).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 117).toBitVec = some 0x66 := by
      rw [←haddr]
      simpa [sliceVexSetupBytes] using hc 27 (by decide)
    have haddr1 : (base+90).toBitVec+BitVec.ofNat 64 28 = (base+.ofNat 117).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 117).toBitVec+1#64) = some 0x66 := by
      rw [←haddr1]
      simpa [sliceVexSetupBytes] using hc 28 (by decide)
    generalize hpc : base+.ofNat 117 = actualPC at h0 h1 ⊢
    exact stepMixed_double66 ⟨d,actualPC⟩ h0 h1

theorem slice_legacy_setup_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [89,92,94,97,102,106,117])
    (hc : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 89).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 89).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 0 (by decide)
    generalize hpc : base+.ofNat 89 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 3 = (base+.ofNat 92).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 92).toBitVec = some 0x74 := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 3 (by decide)
    generalize hpc : base+.ofNat 92 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x74 h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 5 = (base+.ofNat 94).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 94).toBitVec = some 0xf := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 5 (by decide)
    have haddr1 : (base+89).toBitVec+BitVec.ofNat 64 6 = (base+.ofNat 94).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 94).toBitVec+1#64) = some 0xb6 := by
      rw [←haddr1]
      simpa [sliceLegacySetupBytes] using hc 6 (by decide)
    generalize hpc : base+.ofNat 94 = actualPC at h0 h1 ⊢
    exact stepLegacy_scalar_byte fetchF ⟨d,actualPC⟩ 0xf h0 (by decide) (by decide) (by decide)
      (fun _ => ⟨0xb6,h1,by decide⟩)
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 8 = (base+.ofNat 97).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 97).toBitVec = some 0x4b := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 8 (by decide)
    generalize hpc : base+.ofNat 97 = actualPC at h0 ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x4b h0
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 13 = (base+.ofNat 102).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 102).toBitVec = some 0xf := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 13 (by decide)
    have haddr1 : (base+89).toBitVec+BitVec.ofNat 64 14 = (base+.ofNat 102).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 102).toBitVec+1#64) = some 0x1f := by
      rw [←haddr1]
      simpa [sliceLegacySetupBytes] using hc 14 (by decide)
    generalize hpc : base+.ofNat 102 = actualPC at h0 h1 ⊢
    exact stepLegacy_scalar_byte fetchF ⟨d,actualPC⟩ 0xf h0 (by decide) (by decide) (by decide)
      (fun _ => ⟨0x1f,h1,by decide⟩)
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 17 = (base+.ofNat 106).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 106).toBitVec = some 0x66 := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 17 (by decide)
    have haddr1 : (base+89).toBitVec+BitVec.ofNat 64 18 = (base+.ofNat 106).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 106).toBitVec+1#64) = some 0x66 := by
      rw [←haddr1]
      simpa [sliceLegacySetupBytes] using hc 18 (by decide)
    generalize hpc : base+.ofNat 106 = actualPC at h0 h1 ⊢
    exact stepMixed_double66 ⟨d,actualPC⟩ h0 h1
  · subst pc
    have haddr : (base+89).toBitVec+BitVec.ofNat 64 28 = (base+.ofNat 117).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have h0 : d.dmem.get? (base+.ofNat 117).toBitVec = some 0x66 := by
      rw [←haddr]
      simpa [sliceLegacySetupBytes] using hc 28 (by decide)
    have haddr1 : (base+89).toBitVec+BitVec.ofNat 64 29 = (base+.ofNat 117).toBitVec+1#64 := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      repeat rw [BitVec.add_assoc]
      rfl
    have h1 : d.dmem.get? ((base+.ofNat 117).toBitVec+1#64) = some 0x66 := by
      rw [←haddr1]
      simpa [sliceLegacySetupBytes] using hc 29 (by decide)
    generalize hpc : base+.ofNat 117 = actualPC at h0 h1 ⊢
    exact stepMixed_double66 ⟨d,actualPC⟩ h0 h1

end Mochi.Machine.Mmap
