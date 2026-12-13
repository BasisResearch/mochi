import MochiMmap.HeaderCopyAll
import MochiMmap.MapHeaderPrepare

namespace Mochi.Machine.Mmap

/-- The native pointer/size prefix occupies different bytes from its saved header. -/
theorem native_prefix_header_disjoint (map : BitVec 64) (i j : Nat) (hi : i < 16) (hj : j < 16) :
    map+BitVec.ofNat 64 i ≠ (map+16#64)+BitVec.ofNat 64 j := by
  intro heq
  have h : BitVec.ofNat 64 i=16#64+BitVec.ofNat 64 j :=
    (BitVec.add_right_inj map).mp (by simpa only [BitVec.add_assoc] using heq)
  have hn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat,BitVec.toNat_add] at hn
  omega

/-- Publishing the pointer preserves every native struct word at offsets
from eight through thirty-two, including the file size and header storage. -/
theorem native_pointer_store_load (mem : DataMem) (map : BitVec 64) (value : Int)
    (offset width : Nat) (hlo : 8 ≤ offset) (hhi : offset+width ≤ 32) :
    Mem.loadInt (Mem.storeInt mem map 8 value) (map+BitVec.ofNat 64 offset) width =
      Mem.loadInt mem (map+BitVec.ofNat 64 offset) width := by
  have h := load_store_offsets_disjoint mem map 0 offset 8 width value
    (by decide) (by omega) (Or.inl hlo)
  simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using h

theorem header_published_storage (mem : DataMem) (map : BitVec 64) (value : Int)
    (hstorage : ∀ offset width : Nat, offset+width ≤ 32 → ∃ word : Int,
      Mem.loadInt mem (map+BitVec.ofNat 64 offset) width = some word) :
    ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt (Mem.storeInt mem map 8 value) ((map+16#64)+BitVec.ofNat 64 offset) width = some word := by
  intro offset width hfit
  obtain ⟨word,hword⟩ := hstorage (16+offset) width (by omega)
  refine ⟨word,?_⟩
  have haddr : (map+16#64)+BitVec.ofNat 64 offset=map+BitVec.ofNat 64 (16+offset) := by
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
  rw [haddr,native_pointer_store_load mem map value (16+offset) width (by omega) (by omega)]
  exact hword

/-- Selected immutable code bytes retain all four complete header blocks. -/
theorem HeaderCopyCode.frame {large : Bool} {before after : DataMem} {pc : Int64}
    (owned : BitVec 64 → Prop) (hc : HeaderCopyCode large before pc)
    (hframe : ∀ p, owned p → after.get? p=before.get? p)
    (hDispatchOwned : ∀ i, i < 29 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hQwordsOwned : ∀ i, i < 57 → owned ((mapHeaderDispatchTarget large pc).toBitVec+BitVec.ofNat 64 i))
    (hDwordsOwned : ∀ i, i < 24 → owned ((mapHeaderFourTarget large (pc+10)).toBitVec+BitVec.ofNat 64 i))
    (hTinyOwned : ∀ i, i < 37 → owned ((mapHeaderNonzeroTarget large (pc+20)).toBitVec+BitVec.ofNat 64 i)) :
    HeaderCopyCode large after pc := by
  refine ⟨?_,?_,?_,?_⟩
  · exact bytesAt_frame hframe (fun i hi => hDispatchOwned i (by simpa only [header_dispatch_length] using hi)) hc.dispatch
  · exact bytesAt_frame hframe (fun i hi => hQwordsOwned i (by simpa only [map_header_bulk_length] using hi)) hc.qwords
  · exact bytesAt_frame hframe (fun i hi => hDwordsOwned i (by cases large <;> simpa [mapHeaderSmallBytes] using hi)) hc.dwords
  · exact bytesAt_frame hframe (fun i hi => hTinyOwned i (by cases large <;> simpa [mapHeaderTinyBytes] using hi)) hc.tiny

end Mochi.Machine.Mmap
