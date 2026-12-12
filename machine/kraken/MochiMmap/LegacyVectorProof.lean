import MochiMmap.LegacyVectorFetch
import MochiMmap.VectorBytes

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem legacy_movq_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec legacyMovqBytes) :
    legacyVectorFetch mem pc = some ⟨5,.movq .mm0 .rbp⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  simp [legacyMovqBytes] at h0 h1 h2 h3 h4
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,
    Encoding.decodeLegacyVector,Encoding.legacyVectorRaw,Encoding.vectorRegister,
    Encoding.extendedReg,Encoding.memory,Encoding.unsigned,Encoding.signed,h0,h1,h2,h3,h4]

theorem legacy_unpack_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec legacyUnpackBytes) :
    legacyVectorFetch mem pc = some ⟨4,.unpackLowQ .mm0 .mm0 .mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp [legacyUnpackBytes] at h0 h1 h2 h3
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,
    Encoding.decodeLegacyVector,Encoding.legacyVectorRaw,Encoding.vectorRegister,
    Encoding.extendedReg,Encoding.memory,Encoding.unsigned,Encoding.signed,h0,h1,h2,h3]

theorem legacy_store_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec legacyStoreBytes) :
    legacyVectorFetch mem pc = some ⟨4,.store128 ⟨some (.reg .rcx),none,.int64 8⟩ .mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp [legacyStoreBytes] at h0 h1 h2 h3
  simp [legacyVectorFetch,legacyVectorFetchAux,legacyVectorExact,
    Encoding.decodeLegacyVector,Encoding.legacyVectorRaw,Encoding.vectorRegister,
    Encoding.extendedReg,Encoding.memory,Encoding.unsigned,Encoding.signed,h0,h1,h2,h3]

end Mochi.Machine.Mmap
