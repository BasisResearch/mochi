import MochiMmap.ExternalLegacyWrap
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap

/-- The complete constructor engine preserves ordinary scalar opcode effects. -/
theorem constructor_scalar_nonprefix (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (byte : UInt8) (hb : s.data.dmem.get? s.pc.toBitVec=some byte)
    (h4 : byte ≠ 0xc4) (h5 : byte ≠ 0xc5) (hf3 : byte ≠ 0xf3)
    (h66 : byte ≠ 0x66) (h0f : byte ≠ 0x0f) :
    stepConstructorVectorUsing lookup s=stepWith lookup s := by
  rw [stepConstructorVectorUsing_nonprefix lookup s byte hb h4 hf3]
  exact stepLegacy_nonprefix lookup s byte hb h4 h5 h66 h0f

/-- Scalar conditional branches and zero extension survive the mixed SIMD decoder. -/
theorem constructor_scalar_0f (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (second : UInt8)
    (hFirst : s.data.dmem.get? s.pc.toBitVec=some 0x0f)
    (hSecond : s.data.dmem.get? (s.pc.toBitVec+1#64)=some second) (h11 : second ≠ 0x11) :
    stepConstructorVectorUsing lookup s=stepWith lookup s := by
  rw [stepConstructorVectorUsing_nonprefix lookup s 0x0f hFirst (by decide) (by decide)]
  exact stepLegacy_scalar_byte lookup s 0x0f hFirst (by decide) (by decide) (by decide)
    (fun _ => ⟨second,hSecond,h11⟩)

/-- ENDBR64's F3 prefix retains its original scalar instruction meaning. -/
theorem constructor_endbr64 (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (hBytes : BytesAt s.data.dmem s.pc.toBitVec [0xf3,0x0f,0x1e,0xfa]) :
    stepConstructorVectorUsing lookup s=stepWith lookup s := by
  have h0 := hBytes 0 (by decide)
  have h1 := hBytes 1 (by decide)
  have h2 := hBytes 2 (by decide)
  simp only [BitVec.add_zero] at h0
  have h1' : s.data.dmem.get? (s.pc.toBitVec+1#64)=some 0x0f := h1
  have h2' : s.data.dmem.get? (s.pc.toBitVec+2#64)=some 0x1e := h2
  have hReject : constructorVectorFetch s.data.dmem s.pc=none := by
    unfold constructorVectorFetch
    rw [constructorVectorFetchAux]
    simp only [show constructorVectorExact []=none by rfl,List.length_nil,BitVec.add_zero,h0]
    change constructorVectorFetchAux _ 14 [0xf3]=none
    rw [constructorVectorFetchAux]
    simp only [show constructorVectorExact [0xf3]=none by rfl,List.length_cons,List.length_nil,
      show BitVec.ofNat 64 1=1#64 by rfl,h1']
    change constructorVectorFetchAux _ 13 [0xf3,0x0f]=none
    rw [constructorVectorFetchAux]
    simp only [show constructorVectorExact [0xf3,0x0f]=none by rfl,List.length_cons,List.length_nil,
      h2']
    change constructorVectorFetchAux _ 12 [0xf3,0x0f,0x1e]=none
    apply constructor_vector_aux_reject
    intro tail
    rfl
  rw [stepConstructorVectorUsing_base lookup s hReject]
  exact stepLegacy_nonprefix lookup s 0xf3 h0 (by decide) (by decide) (by decide) (by decide)

/-- The scalar word-store prefix excludes every supported legacy SIMD form. -/
theorem legacy_66_c7_reject (tail : List UInt8) :
    Encoding.legacyVectorRaw ([0x66,0xc7]++tail)=none := by
  unfold Encoding.legacyVectorRaw
  simp only [List.cons_append,List.nil_append]
  split <;> simp_all
  rename_i h
  rw [←h.1]
  simp

/-- The emitted scalar header tag store uses the original scalar effects. -/
theorem constructor_scalar_66_c7 (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (hBytes : BytesAt s.data.dmem s.pc.toBitVec [0x66,0xc7]) :
    stepConstructorVectorUsing lookup s=stepWith lookup s := by
  have h0 : s.data.dmem.get? s.pc.toBitVec=some 0x66 := by simpa using hBytes 0 (by decide)
  have h1 : s.data.dmem.get? (s.pc.toBitVec+1#64)=some 0xc7 := hBytes 1 (by decide)
  have hReject : legacyVectorFetch s.data.dmem s.pc=none := by
    unfold legacyVectorFetch
    rw [legacyVectorFetchAux]
    simp only [show legacyVectorExact []=none by rfl,List.length_nil,
      BitVec.add_zero,h0]
    change legacyVectorFetchAux _ 14 [0x66]=none
    rw [legacyVectorFetchAux]
    simp only [show legacyVectorExact [0x66]=none by rfl,List.length_cons,List.length_nil,
      show BitVec.ofNat 64 1=1#64 by rfl,h1]
    change legacyVectorFetchAux _ 13 [0x66,0xc7]=none
    exact legacy_aux_reject _ _ _ legacy_66_c7_reject
  rw [stepConstructorVectorUsing_nonprefix lookup s 0x66 h0 (by decide) (by decide),
    stepLegacyVectorUsing_base lookup s hReject]
  apply stepVectorUsing_scalar
  · rw [h0]
    decide
  · rw [h0]
    decide

/-- Every actual E8 CALL uses the earlier scalar call semantics in the full engine. -/
theorem constructor_call (fsBase : BitVec 64) (s : MachineState)
    (hFirst : s.data.dmem.get? s.pc.toBitVec=some 0xe8) :
    stepConstructorVectorUsing (fetchG fsBase) s=stepWith fetchF s := by
  rw [constructor_scalar_nonprefix (fetchG fsBase) s 0xe8 hFirst
    (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold stepWith
  rw [fetchG_non_fs fsBase s.data.dmem s.pc (by rw [hFirst]; decide)]

end Mochi.Machine.Mmap
