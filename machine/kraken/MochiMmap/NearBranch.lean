import MochiMmap.CanaryBase

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The base decoder's ModRM fallback rejects the near-JNE opcode. -/
theorem twoByte_nz_none (p : Encoding.Prefix) (m : UInt8) (bytes : List UInt8) :
    twoByte p 0x85 m bytes = none := by
  simp [twoByte]

theorem raw_nz_partial (pc : Int64) (a : UInt8) (bytes : List UInt8)
    (h : unsigned 4 (a::bytes) = none) :
    raw pc (0x0f::0x85::a::bytes) = none := by
  have hr : relative pc 0x0f (0x85::a::bytes) = none := by
    change (unsigned 4 (a::bytes)).bind _ = none
    rw [h]
    rfl
  change (match relative pc 0x0f (0x85::a::bytes) with
    | some result => some result
    | none => raw.general ⟨0,false,false,0,0,0,0⟩ 0x0f (0x85::a::bytes)) = none
  rw [hr]
  change (twoByte ⟨0,false,false,0,0,0,0⟩ 0x85 a bytes).map
    (fun (kind,n,tail) => ((⟨0+3+n,kind⟩ : Decoded),tail)) = none
  rw [twoByte_nz_none]
  rfl

theorem decodeG_nz_3 (fsBase : BitVec 64) (pc : Int64) (a : UInt8) :
    decodeG fsBase pc [0x0f,0x85,a] = none := by
  rw [decodeG_non_fs fsBase pc _ (by change (some 0x0f : Option UInt8) ≠ some 0x64; decide),decodeF,decodeE,decodeD,decodeC,decodeOne,
    raw_nz_partial pc a [] (by rfl)]
  rfl

theorem decodeG_nz_4 (fsBase : BitVec 64) (pc : Int64) (a b : UInt8) :
    decodeG fsBase pc [0x0f,0x85,a,b] = none := by
  rw [decodeG_non_fs fsBase pc _ (by change (some 0x0f : Option UInt8) ≠ some 0x64; decide),decodeF,decodeE,decodeD,decodeC,decodeOne,
    raw_nz_partial pc a [b] (by rfl)]
  rfl

theorem decodeG_nz_5 (fsBase : BitVec 64) (pc : Int64) (a b c : UInt8) :
    decodeG fsBase pc [0x0f,0x85,a,b,c] = none := by
  rw [decodeG_non_fs fsBase pc _ (by change (some 0x0f : Option UInt8) ≠ some 0x64; decide),decodeF,decodeE,decodeD,decodeC,decodeOne,
    raw_nz_partial pc a [b,c] (by rfl)]
  rfl

theorem decodeG_nz_6 (fsBase : BitVec 64) (pc : Int64) (a b c z : UInt8) :
    decodeG fsBase pc [0x0f,0x85,a,b,c,z] =
      some (⟨6,.branch (some .nz) (pc+6+rel32Offset a b c z)⟩,[]) := by rfl

/-- The incremental fetch rejects every incomplete prefix of the supplied
near-JNE instruction and decodes all four displacement bytes exactly. -/
theorem rel32_nz_fetchG (fsBase : BitVec 64) {mem : DataMem} (pc : Int64) (a b c z : UInt8)
    (hc : BytesAt mem pc.toBitVec [0x0f,0x85,a,b,c,z]) :
    fetchG fsBase mem pc = some ⟨6,.branch (some .nz) (pc+6+rel32Offset a b c z)⟩ := by
  have h : fetchAuxWith (decodeG fsBase) (fun i => ([0x0f,0x85,a,b,c,z].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨6,.branch (some .nz) (pc+6+rel32Offset a b c z)⟩ := by
    simp only [Int64.add_zero]
    change fetchAuxWith (decodeG fsBase) (fun i => ([0x0f,0x85,a,b,c,z].drop 0)[i]?)
      pc 12 [0x0f,0x85,a] = _
    rw [fetchAuxWith,exactWith,decodeG_nz_3]
    change fetchAuxWith (decodeG fsBase) (fun i => ([0x0f,0x85,a,b,c,z].drop 0)[i]?)
      pc 11 [0x0f,0x85,a,b] = _
    rw [fetchAuxWith,exactWith,decodeG_nz_4]
    change fetchAuxWith (decodeG fsBase) (fun i => ([0x0f,0x85,a,b,c,z].drop 0)[i]?)
      pc 10 [0x0f,0x85,a,b,c] = _
    rw [fetchAuxWith,exactWith,decodeG_nz_5]
    change fetchAuxWith (decodeG fsBase) (fun i => ([0x0f,0x85,a,b,c,z].drop 0)[i]?)
      pc 9 [0x0f,0x85,a,b,c,z] = _
    rw [fetchAuxWith,exactWith,decodeG_nz_6]
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by simp) h

end Mochi.Machine.Mmap
