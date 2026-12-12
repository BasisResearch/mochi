import MochiMmap.SliceReturn
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_short_return_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [156,160,163,164,165,167,169])
    (hc : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h
  · subst pc
    have hh := hc 0 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 156).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 156).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 156 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 4 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 4 = (base+.ofNat 160).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 160).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 160 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 7 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 7 = (base+.ofNat 163).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 163).toBitVec = some 0x5b := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 163 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x5b hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 8 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 8 = (base+.ofNat 164).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 164).toBitVec = some 0x5d := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 164 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x5d hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 9 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 9 = (base+.ofNat 165).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 165).toBitVec = some 0x41 := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 165 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x41 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 11 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 11 = (base+.ofNat 167).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 167).toBitVec = some 0x41 := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 167 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x41 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 13 (by decide)
    have haddr : (base+156).toBitVec+BitVec.ofNat 64 13 = (base+.ofNat 169).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 169).toBitVec = some 0xc3 := by
      rw [←haddr]
      simpa [sliceShortReturnBytes] using hh
    generalize hpc : base+.ofNat 169 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0xc3 hb
      (by decide) (by decide) (by decide) (by decide)

theorem slice_short_returns_concrete (d caller : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hs : ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] → base+.ofNat pc ≠ stop)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rcx)
      7 ⟨d,base+156⟩ := by
  exact slice_short_returns (stepLegacyVectorUsing fetchF) d caller base stop
    (fun e pc hp hbytes => slice_short_return_scalar e base pc hp hbytes) hc hs hstack

theorem slice_payload_return_scalar (d : MachineData) (base : Int64) (pc : Nat)
    (hp : pc ∈ [211,215,216,217,220,222,224])
    (hc : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+.ofNat pc⟩ = stepWith fetchF ⟨d,base+.ofNat pc⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h
  · subst pc
    have hh := hc 0 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 0 = (base+.ofNat 211).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 211).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 211 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 4 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 4 = (base+.ofNat 215).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 215).toBitVec = some 0x5b := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 215 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x5b hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 5 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 5 = (base+.ofNat 216).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 216).toBitVec = some 0x5d := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 216 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x5d hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 6 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 6 = (base+.ofNat 217).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 217).toBitVec = some 0x48 := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 217 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 9 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 9 = (base+.ofNat 220).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 220).toBitVec = some 0x41 := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 220 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x41 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 11 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 11 = (base+.ofNat 222).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 222).toBitVec = some 0x41 := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 222 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x41 hb
      (by decide) (by decide) (by decide) (by decide)
  · subst pc
    have hh := hc 13 (by decide)
    have haddr : (base+211).toBitVec+BitVec.ofNat 64 13 = (base+.ofNat 224).toBitVec := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat,Int64.toBitVec_ofNat']
      rw [BitVec.add_assoc]
      rfl
    have hb : d.dmem.get? (base+.ofNat 224).toBitVec = some 0xc3 := by
      rw [←haddr]
      simpa [slicePayloadReturnBytes] using hh
    generalize hpc : base+.ofNat 224 = actualPC at hb ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0xc3 hb
      (by decide) (by decide) (by decide) (by decide)

theorem slice_payload_returns_concrete (d caller : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (hs : ∀ pc : Nat, pc ∈ [211,215,216,217,220,222,224] → base+.ofNat pc ≠ stop)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (U8Result { caller with dmem := d.dmem,zmms := d.zmms } d.regs.rcx)
      7 ⟨d,base+211⟩ := by
  exact slice_payload_returns (stepLegacyVectorUsing fetchF) d caller base stop
    (fun e pc hp hbytes => slice_payload_return_scalar e base pc hp hbytes) hc hs hstack

end Mochi.Machine.Mmap
