module

public import MochiMmap.Machine
import all Kraken.Mem

@[expose] public section
namespace Mochi.Machine.Mmap
open Encoding

/-- A successful fetch uses only the supplied instruction bytes. -/
theorem fetchAux_of_bytes {read : Nat → Option UInt8} {code : List UInt8}
    (hread : ∀ i, i < code.length → read i = code[i]?)
    {pc : Int64} {fuel : Nat} {bytes : List UInt8} {d : Decoded}
    (h : fetchAux (fun i => code[i]?) pc fuel bytes = some d) :
    fetchAux read pc fuel bytes = some d := by
  induction fuel generalizing bytes with
  | zero =>
    cases hd : decodeExact pc bytes <;> simpa [fetchAux, hd] using h
  | succ n ih =>
    cases hd : decodeExact pc bytes with
    | some decoded => simpa [fetchAux, hd] using h
    | none =>
      cases hb : code[bytes.length]? with
      | none => simp [fetchAux, hd, hb] at h
      | some b =>
        have hi : bytes.length < code.length := List.getElem?_eq_some_iff.mp hb |>.1
        have hr := (hread bytes.length hi).trans hb
        simp only [fetchAux, hd, hb] at h
        simpa only [fetchAux, hd, hr] using ih h

/-- Restrict a loaded symbol to the bytes of one instruction. -/
theorem fetch_of_loaded {m : DataMem} {code : List UInt8} (hc : BytesAt m 0 code)
    (pc : Nat) (hp : pc < code.length) {d : Decoded}
    (h : fetchAux (fun i => (code.drop pc)[i]?) (.ofNat pc) 15 [] = some d) :
    fetch m (.ofNat pc) = some d := by
  apply fetchAux_of_bytes (code := code.drop pc) ?_ h
  intro i hi
  have hk : pc + i < code.length := by
    simp only [List.length_drop] at hi
    omega
  have he := hc (pc + i) hk
  change m.get? (0 + BitVec.ofNat 64 (pc + i)) = some code[pc + i]! at he
  have he' : m.get? (BitVec.ofNat 64 (pc + i)) = some code[pc + i]! := by simpa using he
  have ha : (Int64.ofNat pc).toBitVec + BitVec.ofNat 64 i = BitVec.ofNat 64 (pc + i) := by
    simp [Int64.toBitVec_ofNat, BitVec.ofNat_add]
  rw [ha, he']
  rw [List.getElem?_drop, List.getElem?_eq_getElem hk, getElem!_pos code (pc + i) hk]

theorem fetch_of_loaded_at {m : DataMem} {base : Int64} {code : List UInt8}
    (hc : BytesAt m base.toBitVec code) (pc : Nat) (hp : pc < code.length)
    {d : Decoded}
    (h : fetchAux (fun i => (code.drop pc)[i]?) (base + .ofNat pc) 15 [] = some d) :
    fetch m (base + .ofNat pc) = some d := by
  apply fetchAux_of_bytes (code := code.drop pc) ?_ h
  intro i hi
  have hk : pc + i < code.length := by
    simp only [List.length_drop] at hi
    omega
  have he := hc (pc + i) hk
  change m.get? (base.toBitVec + BitVec.ofNat 64 (pc + i)) = some code[pc + i]! at he
  have ha : (base + Int64.ofNat pc).toBitVec + BitVec.ofNat 64 i =
      base.toBitVec + BitVec.ofNat 64 (pc + i) := by
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  rw [ha, he]
  rw [List.getElem?_drop, List.getElem?_eq_getElem hk, getElem!_pos code (pc + i) hk]

end Mochi.Machine.Mmap
