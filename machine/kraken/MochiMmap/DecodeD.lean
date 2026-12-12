module

public import MochiMmap.DecodeC
public import MochiMmap.Execute

@[expose] public section
namespace Mochi.Machine.Mmap.Encoding

/-- Legacy prefixes accepted for the non-accessing multi-byte NOP form. -/
def nopPrefixes : List UInt8 → Nat × Bool × List UInt8
  | 0x66 :: bytes =>
      let (n, _, rest) := nopPrefixes bytes
      (n+1, true, rest)
  | 0x2e :: bytes =>
      let (n, op16, rest) := nopPrefixes bytes
      (n+1, op16, rest)
  | bytes => (0, false, bytes)

def prefixedNop (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (n, op16, rest) := nopPrefixes bytes
  let 0x0f :: 0x1f :: m :: operands := rest | none
  if n = 0 ∨ m.toNat / 8 % 8 ≠ 0 then none else do
    let p : Prefix := ⟨n, false, op16, 0, 0, 0, 0⟩
    let (kind, used, tail) ← twoByte p 0x1f m operands
    return (⟨n+3+used, kind⟩, tail)

/-- Byte CMP and SETcc forms use the shared REX, ModRM and condition decoder. -/
def byteForms (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (p, rest) ← prefixes bytes
  if p.op16 then none else do
    let op :: tail := rest | none
    if op = 0x38 ∨ op = 0x3a then do
      let m :: operands := tail | none
      let r ← regOf p .W8 (m.toNat / 8 % 8) p.r
      let (other, used, remaining) ← rmOperand p .W8 (m.toNat / 64) (m.toNat % 8) operands
      let operation := if op = 0x38 then Operation.cmp other (.reg r)
        else Operation.cmp (.reg r) (.regOrMem other)
      return (⟨p.size+2+used, plain .W8 operation⟩, remaining)
    else if op = 0x0f then do
      let cc :: m :: operands := tail | none
      if cc.toNat / 16 ≠ 9 ∨ p.r ≠ 0 ∨ m.toNat / 8 % 8 ≠ 0 then none else do
        let condition ← condition (cc.toNat % 16)
        let (dst, used, remaining) ← rmOperand p .W8 (m.toNat / 64) (m.toNat % 8) operands
        return (⟨p.size+3+used, plain .W8 (.setcc condition dst)⟩, remaining)
    else none

/-- Additional forms retain every successful C decoder result. -/
def decodeD (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeC pc bytes with
  | some result => some result
  | none => do
    let (decoded, tail) ← prefixedNop bytes <|> byteForms bytes
    if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size = tail then some (decoded, tail)
    else none

theorem decodeD_eq_of_some {pc : Int64} {bytes tail : List UInt8} {d : Decoded}
    (h : decodeC pc bytes = some (d, tail)) : decodeD pc bytes = some (d, tail) := by
  simp only [decodeD, h]

def scanD : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, bytes => do
    let (decoded, tail) ← decodeD pc bytes
    let rest ← scanD n (pc + .ofNat decoded.size) tail
    return (pc, decoded) :: rest

theorem scanD_eq_of_some {fuel : Nat} {pc : Int64} {bytes : List UInt8}
    {listing : List (Int64 × Decoded)} (h : scanC fuel pc bytes = some listing) :
    scanD fuel pc bytes = some listing := by
  induction fuel generalizing pc bytes listing with
  | zero =>
    cases bytes with
    | nil => simpa [scanD, scanC] using h
    | cons _ _ => simp [scanC] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [scanD, scanC] using h
    | cons b bs =>
      cases hd : decodeC pc (b :: bs) with
      | none => simp [scanC, hd] at h
      | some pair =>
        rcases pair with ⟨decoded, tail⟩
        have he := decodeD_eq_of_some hd
        cases hr : scanC n (pc + .ofNat decoded.size) tail with
        | none => simp [scanC, hd, hr] at h
        | some result =>
          have hi := ih hr
          simpa [scanC, scanD, hd, he, hr, hi] using h

end Mochi.Machine.Mmap.Encoding

namespace Mochi.Machine.Mmap

def fetchD (m : DataMem) (pc : Int64) : Option Encoding.Decoded :=
  fetchWith Encoding.decodeD m pc

end Mochi.Machine.Mmap
