import MochiMmap.VectorFetch
import MochiMmap.VectorBytes

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem vector_movq_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec vectorMovqBytes) :
    vectorFetch mem pc = some ⟨5,.movq .mm1 .rbp⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  simp [vectorMovqBytes] at h0 h1 h2 h3 h4
  simp [vectorFetch,vectorFetchAux,vectorExact,Encoding.decodeVector,Encoding.vectorRaw,
    Encoding.vectorRegister,Encoding.extendedReg,Encoding.memory,Encoding.unsigned,
    Encoding.signed,h0,h1,h2,h3,h4]

theorem vector_unpack_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec vectorUnpackBytes) :
    vectorFetch mem pc = some ⟨4,.unpackLowQ .mm0 .mm1 .mm1⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  simp [vectorUnpackBytes] at h0 h1 h2 h3
  simp [vectorFetch,vectorFetchAux,vectorExact,Encoding.decodeVector,Encoding.vectorRaw,
    Encoding.vectorRegister,Encoding.extendedReg,Encoding.memory,Encoding.unsigned,
    Encoding.signed,h0,h1,h2,h3]

theorem vector_store_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec vectorStoreBytes) :
    vectorFetch mem pc = some ⟨5,.store128 ⟨some (.reg .rcx),none,.int64 8⟩ .mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  simp [vectorStoreBytes] at h0 h1 h2 h3 h4
  simp [vectorFetch,vectorFetchAux,vectorExact,Encoding.decodeVector,Encoding.vectorRaw,
    Encoding.vectorRegister,Encoding.extendedReg,Encoding.memory,Encoding.unsigned,
    Encoding.signed,h0,h1,h2,h3,h4]

end Mochi.Machine.Mmap
