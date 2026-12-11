module

public import MochiMmap.Decode

@[expose] public section
namespace Mochi.Machine.Mmap.Encoding

/-- Additional GCC forms for the mmap word reader. The operands are decoded
from the same prefix, ModRM, SIB and immediate fields as the base decoder. -/
def extraRaw (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (p, rest) ← prefixes bytes
  let op :: m :: operands := rest | none
  let mode := m.toNat / 64
  let field := m.toNat / 8 % 8
  let rm := m.toNat % 8
  if op = 0xf6 then do
    if p.op16 ∨ p.r ≠ 0 ∨ field ≠ 0 then none else do
      let (dst, used, remaining) ← rmOperand p .W8 mode rm operands
      let (value, tail) ← imm 1 remaining
      return (⟨p.size + 3 + used, plain .W8 (.test dst (.imm value))⟩, tail)
  else if op = 0x08 ∨ op = 0x09 ∨ op = 0x0a ∨ op = 0x0b then do
    let w := if op = 0x08 ∨ op = 0x0a then Width.W8 else p.width
    if w = .W8 ∧ p.op16 then none else do
      let register ← regOf p w field p.r
      let (other, used, tail) ← rmOperand p w mode rm operands
      let operation := if op = 0x08 ∨ op = 0x09 then
          Operation.or other (.reg register)
        else Operation.or (.reg register) (.regOrMem other)
      return (⟨p.size + 2 + used, plain w operation⟩, tail)
  else none

/-- The base decoder keeps precedence. Additional forms receive the same
positive-consumption and 15-byte length checks. -/
def decodeC (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeOne pc bytes with
  | some result => some result
  | none => do
    let (d, tail) ← extraRaw bytes
    if 0 < d.size ∧ d.size ≤ 15 ∧ d.size ≤ bytes.length ∧ bytes.drop d.size = tail then
      some (d, tail)
    else none

/-- Every result already proved about the base decoder is retained. -/
theorem decodeC_eq_of_some {pc : Int64} {bytes tail : List UInt8} {d : Decoded}
    (h : decodeOne pc bytes = some (d, tail)) : decodeC pc bytes = some (d, tail) := by
  simp [decodeC, h]

/-- The extra forms always consume exactly their encoded bytes. -/
theorem extra_consumption {bytes tail : List UInt8} {d : Decoded}
    (h : decodeC 0 bytes = some (d, tail)) (hb : decodeOne 0 bytes = none) :
    0 < d.size ∧ d.size ≤ 15 ∧ d.size ≤ bytes.length ∧ bytes.drop d.size = tail := by
  unfold decodeC at h
  rw [hb] at h
  cases he : extraRaw bytes with
  | none => simp [he] at h
  | some pair =>
    rcases pair with ⟨decoded, rest⟩
    rw [he] at h
    change (if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size = rest then some (decoded, rest) else none) = some (d, tail) at h
    split at h
    · cases Option.some.inj h
      assumption
    · contradiction


def scanC : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, pc, bytes => do
    let (d, tail) ← decodeC pc bytes
    let rest ← scanC n (pc + .ofNat d.size) tail
    return (pc, d) :: rest

/-- Existing decoded listings retain their complete instruction sequences. -/
theorem scanC_eq_of_some {fuel : Nat} {pc : Int64} {bytes : List UInt8}
    {listing : List (Int64 × Decoded)} (h : scan fuel pc bytes = some listing) :
    scanC fuel pc bytes = some listing := by
  induction fuel generalizing pc bytes listing with
  | zero =>
    cases bytes with
    | nil => simpa [scanC, scan] using h
    | cons _ _ => simp [scan] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [scanC, scan] using h
    | cons b bs =>
      cases hd : decodeOne pc (b :: bs) with
      | none => simp [scan, hd] at h
      | some pair =>
        rcases pair with ⟨decoded, tail⟩
        have he := decodeC_eq_of_some hd
        cases hr : scan n (pc + .ofNat decoded.size) tail with
        | none => simp [scan, hd, hr] at h
        | some result =>
          have hi := ih hr
          simpa [scan, scanC, hd, he, hr, hi] using h

end Mochi.Machine.Mmap.Encoding
