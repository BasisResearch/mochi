import MochiMmap.LegacyVectorFetch

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem legacy_aux_reject (read : Nat → Option UInt8) (fuel : Nat) (bytes : List UInt8)
    (h : ∀ tail, Encoding.legacyVectorRaw (bytes++tail) = none) :
    legacyVectorFetchAux read fuel bytes = none := by
  have hexact : legacyVectorExact bytes = none := by
    have hr := h []
    simp only [List.append_nil] at hr
    simp [legacyVectorExact,Encoding.decodeLegacyVector,hr]
  induction fuel generalizing bytes with
  | zero => simp only [legacyVectorFetchAux,hexact]
  | succ n ih =>
    rw [legacyVectorFetchAux,hexact]
    cases hr : read bytes.length with
    | none => rfl
    | some byte =>
      refine ih (bytes++[byte]) ?_ ?_
      · intro tail
        simpa only [List.append_assoc] using h ([byte]++tail)
      · have ht := h [byte]
        simp [legacyVectorExact,Encoding.decodeLegacyVector,ht]

theorem legacy_fetch_nonprefix (mem : DataMem) (pc : Int64) (byte : UInt8)
    (hbyte : mem.get? pc.toBitVec = some byte) (h66 : byte ≠ 0x66) (h0f : byte ≠ 0x0f) :
    legacyVectorFetch mem pc = none := by
  unfold legacyVectorFetch
  rw [legacyVectorFetchAux]
  simp only [show legacyVectorExact [] = none by rfl]
  simp only [List.length_nil,BitVec.add_zero,hbyte]
  change legacyVectorFetchAux _ 14 [byte] = none
  apply legacy_aux_reject
  intro tail
  simp [Encoding.legacyVectorRaw,h66,h0f]

theorem legacy_fetch_nonstore (mem : DataMem) (pc : Int64) (byte : UInt8)
    (hfirst : mem.get? pc.toBitVec = some 0x0f)
    (hsecond : mem.get? (pc.toBitVec+1#64) = some byte) (h11 : byte ≠ 0x11) :
    legacyVectorFetch mem pc = none := by
  unfold legacyVectorFetch
  rw [legacyVectorFetchAux]
  simp only [show legacyVectorExact [] = none by rfl]
  simp only [List.length_nil,BitVec.add_zero,hfirst]
  change legacyVectorFetchAux _ 14 [0x0f] = none
  rw [legacyVectorFetchAux]
  simp only [show legacyVectorExact [0x0f] = none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 1 = 1#64 by rfl,hsecond]
  change legacyVectorFetchAux _ 13 [0x0f,byte] = none
  apply legacy_aux_reject
  intro tail
  simp [Encoding.legacyVectorRaw,h11]

/-- Non-vector opcodes use the supplied scalar decoder in the mixed engine. -/
theorem stepLegacy_nonprefix (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (byte : UInt8) (hb : s.data.dmem.get? s.pc.toBitVec = some byte)
    (h4 : byte ≠ 0xc4) (h5 : byte ≠ 0xc5) (h66 : byte ≠ 0x66) (h0f : byte ≠ 0x0f) :
    stepLegacyVectorUsing lookup s = stepWith lookup s := by
  have hr := legacy_fetch_nonprefix s.data.dmem s.pc byte hb h66 h0f
  rw [stepLegacyVectorUsing_base lookup s hr]
  apply stepVectorUsing_scalar
  · rw [hb]
    exact fun h => h4 (Option.some.inj h)
  · rw [hb]
    exact fun h => h5 (Option.some.inj h)

/-- Scalar bytes in a legacy opcode map remain scalar when their second
opcode byte excludes the supported vector store. -/
theorem stepLegacy_scalar_byte (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (byte : UInt8) (hb : s.data.dmem.get? s.pc.toBitVec = some byte)
    (h4 : byte ≠ 0xc4) (h5 : byte ≠ 0xc5) (h66 : byte ≠ 0x66)
    (hsecond : byte = 0x0f → ∃ second : UInt8,
      s.data.dmem.get? (s.pc.toBitVec+1#64) = some second ∧ second ≠ 0x11) :
    stepLegacyVectorUsing lookup s = stepWith lookup s := by
  have hr : legacyVectorFetch s.data.dmem s.pc = none := by
    by_cases h0f : byte = 0x0f
    · obtain ⟨second,hs,hne⟩ := hsecond h0f
      exact legacy_fetch_nonstore s.data.dmem s.pc second (by simpa only [h0f] using hb) hs hne
    · exact legacy_fetch_nonprefix s.data.dmem s.pc byte hb h66 h0f
  rw [stepLegacyVectorUsing_base lookup s hr]
  apply stepVectorUsing_scalar
  · rw [hb]
    exact fun h => h4 (Option.some.inj h)
  · rw [hb]
    exact fun h => h5 (Option.some.inj h)

end Mochi.Machine.Mmap
