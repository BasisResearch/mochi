import MochiMread.NumberCode
import MochiMmap.DecodeF

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

/-- Retain current scalar forms and reuse the established register-stack decoder. -/
def decodeNumberScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeStringScalar pc bytes with
  | some decoded => some decoded
  | none => match decodeF pc bytes with
    | some decoded => some decoded
    | none => match bytes with
      | 0x49::0xf7::0xe1::tail => some (⟨3,regular .W64 (.mul (reg .r9 .W64))⟩,tail)
      | _ => none

theorem number_string_existing (pc : Int64) (bytes tail : List UInt8) (decoded : Decoded)
    (existing : decodeStringScalar pc bytes=some (decoded,tail)) :
    decodeNumberScalar pc bytes=some (decoded,tail) := by
  simp only [decodeNumberScalar,existing]

theorem number_push_rbx : decodeNumberScalar 0 [0x53]=
    some (⟨1,regular .W64 (.push (Operand.reg (.low .rbx .W64)))⟩,[]) := by rfl

theorem number_pop_rbx : decodeNumberScalar 0 [0x5b]=
    some (⟨1,regular .W64 (.pop (reg .rbx .W64))⟩,[]) := by rfl

theorem number_multiply_r9 : decodeNumberScalar 0 [0x49,0xf7,0xe1]=
    some (⟨3,regular .W64 (.mul (reg .r9 .W64))⟩,[]) := by rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_string_existing
#print axioms Mochi.Machine.Mread.number_push_rbx
#print axioms Mochi.Machine.Mread.number_pop_rbx
#print axioms Mochi.Machine.Mread.number_multiply_r9
