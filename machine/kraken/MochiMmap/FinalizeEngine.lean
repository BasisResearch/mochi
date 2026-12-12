import MochiMmap.Finalize
import MochiMmap.LegacyVectorReject
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem finalize_prefix_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [0,4,8,11,14]) (hc : BytesAt d.dmem base.toBitVec finalizePrefixBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h
  · subst pc
    have hh := hc 0 (by decide)
    have haddr : base.toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 0).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 0).toBitVec = some 0xf3 := by
      rw [←haddr]
      simpa [finalizePrefixBytes] using hh
    generalize hpc : base+.ofNat 0 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0xf3 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 4 (by decide)
    have haddr : base.toBitVec+BitVec.ofNat 64 4 = (base+.ofNat 4).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 4).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrefixBytes] using hh
    generalize hpc : base+.ofNat 4 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 8 (by decide)
    have haddr : base.toBitVec+BitVec.ofNat 64 8 = (base+.ofNat 8).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 8).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrefixBytes] using hh
    generalize hpc : base+.ofNat 8 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 11 (by decide)
    have haddr : base.toBitVec+BitVec.ofNat 64 11 = (base+.ofNat 11).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 11).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrefixBytes] using hh
    generalize hpc : base+.ofNat 11 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 14 (by decide)
    have haddr : base.toBitVec+BitVec.ofNat 64 14 = (base+.ofNat 14).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 14).toBitVec = some 0x75 := by
      rw [←haddr]
      simpa [finalizePrefixBytes] using hh
    generalize hpc : base+.ofNat 14 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x75 hb
      (by decide) (by decide) (by decide) (by decide)

theorem finalize_prepare_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [24,28,31]) (hc : BytesAt d.dmem (base+24).toBitVec finalizePrepareBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h
  · subst pc
    have hh := hc 0 (by decide)
    have haddr : (base+24).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 24).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 24).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrepareBytes] using hh
    generalize hpc : base+.ofNat 24 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 4 (by decide)
    have haddr : (base+24).toBitVec+BitVec.ofNat 64 4 = (base+.ofNat 28).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 28).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrepareBytes] using hh
    generalize hpc : base+.ofNat 28 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 7 (by decide)
    have haddr : (base+24).toBitVec+BitVec.ofNat 64 7 = (base+.ofNat 31).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 31).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizePrepareBytes] using hh
    generalize hpc : base+.ofNat 31 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)

theorem finalize_reload_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [41,46]) (hc : BytesAt d.dmem (base+41).toBitVec finalizeReloadBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h
  · subst pc
    have hh := hc 0 (by decide)
    have haddr : (base+41).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 41).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 41).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizeReloadBytes] using hh
    generalize hpc : base+.ofNat 41 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 5 (by decide)
    have haddr : (base+41).toBitVec+BitVec.ofNat 64 5 = (base+.ofNat 46).toBitVec := by
      simp [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat',BitVec.add_assoc]
    have hb : d.dmem.get? (base+.ofNat 46).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [finalizeReloadBytes] using hh
    generalize hpc : base+.ofNat 46 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)

end Mochi.Machine.Mmap
