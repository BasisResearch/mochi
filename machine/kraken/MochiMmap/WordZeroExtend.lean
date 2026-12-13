import MochiMmap.OpenEpilogue
import MochiMmap.CanaryBase

namespace Mochi.Machine.Mmap.Encoding

/-- The MOVZX r32/r64, r/m16 form uses the existing prefix and ModRM models. -/
def wordZeroExtend (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (p,rest) ← prefixes bytes
  if p.op16 then none else do
    let 0x0f :: 0xb7 :: m :: operands := rest | none
    let dst ← regOf p p.width (m.toNat / 8 % 8) p.r
    let (src,used,tail) ← rmOperand p .W16 (m.toNat / 64) (m.toNat % 8) operands
    return (⟨p.size+3+used,plain p.width (.movzx (w' := .W16) (.reg dst) src)⟩,tail)

def decodeH (fsBase : BitVec 64) (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeG fsBase pc bytes with
  | some result => some result
  | none => do
    let (decoded,tail) ← wordZeroExtend bytes
    if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size=tail then some (decoded,tail) else none

theorem decodeH_eq_of_some {fsBase : BitVec 64} {pc : Int64} {bytes tail : List UInt8} {d : Decoded}
    (h : decodeG fsBase pc bytes = some (d,tail)) : decodeH fsBase pc bytes = some (d,tail) := by
  simp only [decodeH,h]

def scanH (fsBase : BitVec 64) : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,pc,bytes => do
    let (decoded,tail) ← decodeH fsBase pc bytes
    let rest ← scanH fsBase n (pc+.ofNat decoded.size) tail
    return (pc,decoded)::rest

theorem scanH_eq_of_some {fsBase : BitVec 64} {fuel : Nat} {pc : Int64} {bytes : List UInt8}
    {listing : List (Int64 × Decoded)} (h : scanG fsBase fuel pc bytes = some listing) :
    scanH fsBase fuel pc bytes = some listing := by
  induction fuel generalizing pc bytes listing with
  | zero =>
    cases bytes with
    | nil => simpa [scanH,scanG] using h
    | cons _ _ => simp [scanG] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [scanH,scanG] using h
    | cons b bs =>
      cases hd : decodeG fsBase pc (b::bs) with
      | none => simp [scanG,hd] at h
      | some pair =>
        rcases pair with ⟨decoded,tail⟩
        have he := decodeH_eq_of_some hd
        cases hr : scanG fsBase n (pc+.ofNat decoded.size) tail with
        | none => simp [scanG,hd,hr] at h
        | some result =>
          have hi := ih hr
          simpa [scanG,scanH,hd,he,hr,hi] using h

end Mochi.Machine.Mmap.Encoding

namespace Mochi.Machine.Mmap

def fetchH (fsBase : BitVec 64) (mem : DataMem) (pc : Int64) : Option Encoding.Decoded :=
  fetchWith (Encoding.decodeH fsBase) mem pc

end Mochi.Machine.Mmap
