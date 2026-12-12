module

public import MochiMmap.DecodeD

@[expose] public section
namespace Mochi.Machine.Mmap.Encoding

/-- A8 ib tests the low accumulator byte against its encoded immediate byte. -/
def accumulatorByteTest (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (p, rest) ← prefixes bytes
  if p.op16 then none else do
    let 0xa8 :: value :: tail := rest | none
    return (⟨p.size+2, plain .W8 (.test (.reg (.low .rax .W8))
      (.imm (.int64 (.ofNat value.toNat))))⟩, tail)

/-- Existing results have precedence over the additional accumulator form. -/
def decodeE (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeD pc bytes with
  | some result => some result
  | none => do
    let (decoded, tail) ← accumulatorByteTest bytes
    if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size = tail then some (decoded, tail)
    else none

theorem decodeE_eq_of_some {pc : Int64} {bytes tail : List UInt8} {d : Decoded}
    (h : decodeD pc bytes = some (d,tail)) : decodeE pc bytes = some (d,tail) := by
  simp only [decodeE,h]

def scanE : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, bytes => do
    let (decoded, tail) ← decodeE pc bytes
    let rest ← scanE n (pc+.ofNat decoded.size) tail
    return (pc,decoded) :: rest

theorem scanE_eq_of_some {fuel : Nat} {pc : Int64} {bytes : List UInt8}
    {listing : List (Int64 × Decoded)} (h : scanD fuel pc bytes = some listing) :
    scanE fuel pc bytes = some listing := by
  induction fuel generalizing pc bytes listing with
  | zero =>
    cases bytes with
    | nil => simpa [scanE,scanD] using h
    | cons _ _ => simp [scanD] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [scanE,scanD] using h
    | cons b bs =>
      cases hd : decodeD pc (b :: bs) with
      | none => simp [scanD,hd] at h
      | some pair =>
        rcases pair with ⟨decoded,tail⟩
        have he := decodeE_eq_of_some hd
        cases hr : scanD n (pc+.ofNat decoded.size) tail with
        | none => simp [scanD,hd,hr] at h
        | some result =>
          have hi := ih hr
          simpa [scanD,scanE,hd,he,hr,hi] using h

end Mochi.Machine.Mmap.Encoding

namespace Mochi.Machine.Mmap

def fetchE (m : DataMem) (pc : Int64) : Option Encoding.Decoded :=
  fetchWith Encoding.decodeE m pc

end Mochi.Machine.Mmap
