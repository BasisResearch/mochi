module

public import MochiMmap.VectorDecode

@[expose] public section
namespace Mochi.Machine.Mmap

/-- A vector decode is complete exactly when all supplied bytes are consumed. -/
def vectorExact (bytes : List UInt8) : Option VectorDecoded :=
  match Encoding.decodeVector bytes with
  | some (decoded,[]) => some decoded
  | _ => none

/-- Incremental VEX instruction fetch, bounded by the architectural limit. -/
def vectorFetchAux (read : Nat → Option UInt8) : Nat → List UInt8 → Option VectorDecoded
  | fuel, bytes =>
    match vectorExact bytes with
    | some decoded => some decoded
    | none => match fuel with
      | 0 => none
      | n+1 => match read bytes.length with
        | none => none
        | some byte => vectorFetchAux read n (bytes ++ [byte])

def vectorFetch (mem : DataMem) (pc : Int64) : Option VectorDecoded :=
  vectorFetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

/-- The VEX prefix selects the added engine. Every other initial opcode uses
exactly the existing fetched Kraken instruction effects. -/
def stepVector (s : MachineState) : Effects :=
  if s.data.dmem.get? s.pc.toBitVec = some 0xc4 ∨
      s.data.dmem.get? s.pc.toBitVec = some 0xc5 then
    match vectorFetch s.data.dmem s.pc with
    | some decoded => vectorInstruction decoded s
    | none => .unimplemented "unsupported VEX instruction bytes"
  else stepWith fetchE s

theorem stepVector_base (s : MachineState)
    (h4 : s.data.dmem.get? s.pc.toBitVec ≠ some 0xc4)
    (h5 : s.data.dmem.get? s.pc.toBitVec ≠ some 0xc5) :
    stepVector s = stepWith fetchE s := by
  simp only [stepVector,h4,h5,or_self,↓reduceIte]

theorem stepVector_vex (s : MachineState) (decoded : VectorDecoded)
    (hprefix : s.data.dmem.get? s.pc.toBitVec = some 0xc4 ∨
      s.data.dmem.get? s.pc.toBitVec = some 0xc5)
    (hfetch : vectorFetch s.data.dmem s.pc = some decoded) :
    stepVector s = vectorInstruction decoded s := by
  simp only [stepVector,hprefix,↓reduceIte,hfetch]

/-- Select a conservative scalar decoder while retaining the vector engine. -/
def stepVectorUsing (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) : Effects :=
  if s.data.dmem.get? s.pc.toBitVec = some 0xc4 ∨
      s.data.dmem.get? s.pc.toBitVec = some 0xc5 then stepVector s
  else stepWith lookup s

theorem stepVectorUsing_base : stepVectorUsing fetchE = stepVector := by
  funext s
  by_cases h : s.data.dmem.get? s.pc.toBitVec = some 0xc4 ∨
    s.data.dmem.get? s.pc.toBitVec = some 0xc5
  · simp only [stepVectorUsing,h,↓reduceIte]
  · simp only [stepVectorUsing,stepVector,h,↓reduceIte]

theorem stepVectorUsing_scalar (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (h4 : s.data.dmem.get? s.pc.toBitVec ≠ some 0xc4)
    (h5 : s.data.dmem.get? s.pc.toBitVec ≠ some 0xc5) :
    stepVectorUsing lookup s = stepWith lookup s := by
  simp only [stepVectorUsing,h4,h5,or_self,↓reduceIte]

end Mochi.Machine.Mmap
