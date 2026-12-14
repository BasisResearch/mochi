import MochiMread.ScalarFallback
import MochiMread.ParseCode
import Lean.Data.Json

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

def decodeStringScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeParserScalar pc bytes with
  | some decoded => some decoded
  | none => match bytes with
    | 0x45::0x84::0xc9::tail =>
        some (⟨3,regular .W8 (.test (reg .r9 .W8) (operand .r9 .W8))⟩,tail)
    | _ => none

theorem string_scalar_existing (pc : Int64) (bytes tail : List UInt8) (decoded : Decoded)
    (existing : decodeParserScalar pc bytes=some (decoded,tail)) :
    decodeStringScalar pc bytes=some (decoded,tail) := by
  simp only [decodeStringScalar,existing]

theorem string_test_r9 : decodeStringScalar 0 [0x45,0x84,0xc9]=
    some (⟨3,regular .W8 (.test (reg .r9 .W8) (operand .r9 .W8))⟩,[]) := by rfl

def putStringBytes : List UInt8 := [68, 15, 182, 15, 73, 137, 248, 69, 132, 201, 116, 116, 72, 139, 21, 125, 95, 32, 0, 76, 141, 21, 150, 95, 32, 0, 191, 1, 0, 0, 0, 235, 46, 15, 31, 64, 0, 102, 102, 46, 15, 31, 132, 0, 0, 0, 0, 0, 72, 137, 208, 72, 131, 194, 1, 73, 131, 192, 1, 69, 136, 12, 2, 69, 15, 182, 8, 72, 137, 21, 70, 95, 32, 0, 69, 132, 201, 116, 49, 72, 129, 250, 0, 0, 1, 0, 117, 216, 72, 141, 53, 81, 95, 32, 0, 144, 72, 137, 248, 15, 5, 72, 133, 192, 126, 23, 72, 1, 198, 72, 41, 194, 117, 238, 49, 192, 186, 1, 0, 0, 0, 235, 188, 15, 31, 68, 0, 0, 195, 49, 246, 184, 231, 0, 0, 0, 191, 3, 0, 0, 0, 72, 137, 242, 15, 5, 235, 254]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.string_scalar_existing
#print axioms Mochi.Machine.Mread.string_test_r9
