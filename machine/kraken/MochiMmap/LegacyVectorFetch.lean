module

public import MochiMmap.LegacyVector
public import MochiMmap.VectorFetch

@[expose] public section
namespace Mochi.Machine.Mmap

def legacyVectorExact (bytes : List UInt8) : Option VectorDecoded :=
  match Encoding.decodeLegacyVector bytes with
  | some (decoded,[]) => some decoded
  | _ => none

def legacyVectorFetchAux (read : Nat → Option UInt8) : Nat → List UInt8 → Option VectorDecoded
  | fuel, bytes =>
    match legacyVectorExact bytes with
    | some decoded => some decoded
    | none => match fuel with
      | 0 => none
      | n+1 => match read bytes.length with
        | none => none
        | some byte => legacyVectorFetchAux read n (bytes ++ [byte])

def legacyVectorFetch (mem : DataMem) (pc : Int64) : Option VectorDecoded :=
  legacyVectorFetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

/-- A successful legacy vector fetch selects its effects. The existing VEX
engine and caller-selected scalar decoder handle the remaining instructions. -/
def stepLegacyVectorUsing (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) : Effects :=
  match legacyVectorFetch s.data.dmem s.pc with
  | some decoded => legacyVectorInstruction decoded s
  | none => stepVectorUsing lookup s

theorem stepLegacyVectorUsing_base (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (h : legacyVectorFetch s.data.dmem s.pc = none) :
    stepLegacyVectorUsing lookup s = stepVectorUsing lookup s := by
  simp only [stepLegacyVectorUsing,h]

theorem stepLegacyVectorUsing_legacy (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (decoded : VectorDecoded)
    (h : legacyVectorFetch s.data.dmem s.pc = some decoded) :
    stepLegacyVectorUsing lookup s = legacyVectorInstruction decoded s := by
  simp only [stepLegacyVectorUsing,h]

end Mochi.Machine.Mmap
