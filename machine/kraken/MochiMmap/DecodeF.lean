module

public import MochiMmap.DecodeE

@[expose] public section
namespace Mochi.Machine.Mmap.Encoding

/-- Register PUSH and POP use 64-bit stack operands in the emitted code.
The REX.B bit selects the upper general-purpose register bank. -/
def stackRegister (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (p,rest) ← prefixes bytes
  if p.op16 then none else do
    let opcode :: tail := rest | none
    if opcode.toNat < 0x50 ∨ 0x60 ≤ opcode.toNat then none else do
      let register ← extendedReg (opcode.toNat % 8) p.b
      let operation := if opcode.toNat < 0x58 then
        Operation.push (Operand.reg (.low register .W64))
      else Operation.pop (.reg (.low register .W64))
      return (⟨p.size+1,plain .W64 operation⟩,tail)

/-- Existing results have precedence over the added stack-register forms. -/
def decodeF (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeE pc bytes with
  | some result => some result
  | none => do
    let (decoded, tail) ← stackRegister bytes
    if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size = tail then some (decoded, tail)
    else none

theorem decodeF_eq_of_some {pc : Int64} {bytes tail : List UInt8} {d : Decoded}
    (h : decodeE pc bytes = some (d,tail)) : decodeF pc bytes = some (d,tail) := by
  simp only [decodeF,h]

def scanF : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, bytes => do
    let (decoded, tail) ← decodeF pc bytes
    let rest ← scanF n (pc+.ofNat decoded.size) tail
    return (pc,decoded) :: rest

theorem scanF_eq_of_some {fuel : Nat} {pc : Int64} {bytes : List UInt8}
    {listing : List (Int64 × Decoded)} (h : scanE fuel pc bytes = some listing) :
    scanF fuel pc bytes = some listing := by
  induction fuel generalizing pc bytes listing with
  | zero =>
    cases bytes with
    | nil => simpa [scanF,scanE] using h
    | cons _ _ => simp [scanE] at h
  | succ n ih =>
    cases bytes with
    | nil => simpa [scanF,scanE] using h
    | cons b bs =>
      cases hd : decodeE pc (b :: bs) with
      | none => simp [scanE,hd] at h
      | some pair =>
        rcases pair with ⟨decoded,tail⟩
        have he := decodeF_eq_of_some hd
        cases hr : scanE n (pc+.ofNat decoded.size) tail with
        | none => simp [scanE,hd,hr] at h
        | some result =>
          have hi := ih hr
          simpa [scanE,scanF,hd,he,hr,hi] using h

end Mochi.Machine.Mmap.Encoding

namespace Mochi.Machine.Mmap

def fetchF (m : DataMem) (pc : Int64) : Option Encoding.Decoded :=
  fetchWith Encoding.decodeF m pc

end Mochi.Machine.Mmap
