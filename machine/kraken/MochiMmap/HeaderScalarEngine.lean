import MochiMmap.HeaderScalar
import MochiMmap.Mov16

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem header_count_scalar (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+63).toBitVec headerCountBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+63⟩ = stepWith fetchF ⟨d,base+63⟩ := by
  have h0 : d.dmem.get? (base+63).toBitVec = some 0xc7 := by
    have h := hc 0 (by decide)
    simpa [headerCountBytes] using h
  generalize hpc : base+63 = actualPC at h0 ⊢
  exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0xc7 h0
    (by decide) (by decide) (by decide) (by decide)

theorem header_pointer_scalar (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+69).toBitVec headerPointerBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+69⟩ = stepWith fetchF ⟨d,base+69⟩ := by
  have h0 : d.dmem.get? (base+69).toBitVec = some 0x48 := by
    have h := hc 0 (by decide)
    simpa [headerPointerBytes] using h
  generalize hpc : base+69 = actualPC at h0 ⊢
  exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0x48 h0
    (by decide) (by decide) (by decide) (by decide)

theorem header_tag_value_scalar (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+76).toBitVec headerTagValueBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+76⟩ = stepWith fetchF ⟨d,base+76⟩ := by
  have h0 : d.dmem.get? (base+76).toBitVec = some 0xb8 := by
    have h := hc 0 (by decide)
    simpa [headerTagValueBytes] using h
  generalize hpc : base+76 = actualPC at h0 ⊢
  exact stepLegacy_nonprefix fetchF ⟨d,actualPC⟩ 0xb8 h0
    (by decide) (by decide) (by decide) (by decide)

theorem header_tag_store_scalar (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+81).toBitVec headerTagStoreBytes) :
    stepLegacyVectorUsing fetchF ⟨d,base+81⟩ = stepWith fetchF ⟨d,base+81⟩ := by
  have h0 : d.dmem.get? (base+81).toBitVec = some 0x66 := by
    have h := hc 0 (by decide)
    simpa [headerTagStoreBytes] using h
  have h1 : d.dmem.get? ((base+81).toBitVec+1#64) = some 0x89 := by
    have h := hc 1 (by decide)
    simpa [headerTagStoreBytes] using h
  generalize hpc : base+81 = actualPC at h0 h1 ⊢
  exact stepMixed_mov16 ⟨d,actualPC⟩ h0 h1

end Mochi.Machine.Mmap
