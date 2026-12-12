import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem mov16_not_legacy (tail : List UInt8) :
    Encoding.legacyVectorRaw ([0x66,0x89]++tail) = none := by
  simp only [List.cons_append,List.nil_append,Encoding.legacyVectorRaw]
  split <;> simp_all
  rename_i heq
  simp [←heq.1]

theorem legacy_fetch_mov16 (mem : DataMem) (pc : Int64)
    (hfirst : mem.get? pc.toBitVec = some 0x66)
    (hsecond : mem.get? (pc.toBitVec+1#64) = some 0x89) :
    legacyVectorFetch mem pc = none := by
  unfold legacyVectorFetch
  rw [legacyVectorFetchAux]
  simp only [show legacyVectorExact [] = none by rfl]
  simp only [List.length_nil,BitVec.add_zero,hfirst]
  change legacyVectorFetchAux _ 14 [0x66] = none
  rw [legacyVectorFetchAux]
  simp only [show legacyVectorExact [0x66] = none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 1 = 1#64 by rfl,hsecond]
  change legacyVectorFetchAux _ 13 [0x66,0x89] = none
  apply legacy_aux_reject
  exact mov16_not_legacy

theorem stepMixed_mov16 (s : MachineState)
    (hfirst : s.data.dmem.get? s.pc.toBitVec = some 0x66)
    (hsecond : s.data.dmem.get? (s.pc.toBitVec+1#64) = some 0x89) :
    stepLegacyVectorUsing fetchF s = stepWith fetchF s := by
  have hr := legacy_fetch_mov16 s.data.dmem s.pc hfirst hsecond
  rw [stepLegacyVectorUsing_base fetchF s hr]
  apply stepVectorUsing_scalar
  · rw [hfirst]
    decide
  · rw [hfirst]
    decide

end Mochi.Machine.Mmap
