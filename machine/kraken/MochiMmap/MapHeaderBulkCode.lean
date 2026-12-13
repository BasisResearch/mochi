import MochiMmap.MapHeaderCount
import MochiMmap.MapHeaderBranch
import MochiMmap.MapHeaderWords
import MochiMmap.Fragments

namespace Mochi.Machine.Mmap

def mapHeaderBulkBytes (large : Bool) : List UInt8 :=
  mapHeaderCountBytes ++ mapHeaderLastWordBytes ++ mapHeaderEightBytes large ++
  mapHeaderAlignBytes ++ mapHeaderAdvanceBytes ++ mapHeaderFirstWordBytes ++
  mapHeaderFinishBytes ++ mapHeaderDoneBytes large

def mapHeaderBulkTarget (large : Bool) (pc : Int64) : Int64 :=
  pc-.ofNat (if large then 248 else 240)

theorem map_header_bulk_length (large : Bool) : (mapHeaderBulkBytes large).length = 57 := by
  cases large <;> rfl

theorem map_header_bulk_fragments (large : Bool) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (mapHeaderBulkBytes large)) :
    BytesAt mem pc.toBitVec mapHeaderCountBytes ∧
    BytesAt mem (pc+7).toBitVec mapHeaderLastWordBytes ∧
    BytesAt mem (pc+17).toBitVec (mapHeaderEightBytes large) ∧
    BytesAt mem (pc+27).toBitVec mapHeaderAlignBytes ∧
    BytesAt mem (pc+33).toBitVec mapHeaderAdvanceBytes ∧
    BytesAt mem (pc+38).toBitVec mapHeaderFirstWordBytes ∧
    BytesAt mem (pc+47).toBitVec mapHeaderFinishBytes ∧
    BytesAt mem (pc+52).toBitVec (mapHeaderDoneBytes large) := by
  have part (bytes : List UInt8) (offset : Nat)
      (hpart : ((mapHeaderBulkBytes large).drop offset).take bytes.length = bytes)
      (hfit : offset+bytes.length ≤ (mapHeaderBulkBytes large).length) :
      BytesAt mem (pc+.ofNat offset).toBitVec bytes := by
    simpa using bytesAt_fragment_at pc 0 offset (mapHeaderBulkBytes large) bytes (by simpa using hc) hpart hfit
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using part mapHeaderCountBytes 0 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part mapHeaderLastWordBytes 7 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part (mapHeaderEightBytes large) 17 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; simp [mapHeaderEightBytes])
  · exact part mapHeaderAlignBytes 27 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part mapHeaderAdvanceBytes 33 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part mapHeaderFirstWordBytes 38 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part mapHeaderFinishBytes 47 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; decide)
  · exact part (mapHeaderDoneBytes large) 52 (by cases large <;> rfl)
      (by rw [map_header_bulk_length]; simp [mapHeaderDoneBytes])

theorem map_header_bulk_eight_target (large : Bool) (pc : Int64) :
    mapHeaderEightTarget large (pc+17) = mapHeaderBulkTarget large pc := by
  cases large <;> simp only [mapHeaderEightTarget,mapHeaderBulkTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,
    show (17+ -Int64.ofNat 257 : Int64)= -Int64.ofNat 240 by decide,
    show (17+ -Int64.ofNat 265 : Int64)= -Int64.ofNat 248 by decide]

theorem map_header_bulk_done_target (large : Bool) (pc : Int64) :
    mapHeaderDoneTarget large (pc+52) = mapHeaderBulkTarget large pc := by
  cases large <;> simp only [mapHeaderDoneTarget,mapHeaderBulkTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,
    show (52+ -Int64.ofNat 292 : Int64)= -Int64.ofNat 240 by decide,
    show (52+ -Int64.ofNat 300 : Int64)= -Int64.ofNat 248 by decide]

end Mochi.Machine.Mmap
