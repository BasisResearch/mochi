import MochiMread.ErrorCode
import MochiMread.NumberDecoder

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

/-- Preserve earlier scalar instructions and decode the emitted MOVSXD through Kraken. -/
def decodeErrorScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeNumberScalar pc bytes with
  | some decoded => some decoded
  | none => match bytes with
    | 0x48::0x63::0xfd::tail =>
      some (⟨3,regular .W64 (.movsx (w' := .W32) (reg .rdi .W64) (reg .rbp .W32))⟩,tail)
    | _ => none

theorem error_number_existing (pc : Int64) (bytes tail : List UInt8) (decoded : Decoded)
    (existing : decodeNumberScalar pc bytes=some (decoded,tail)) :
    decodeErrorScalar pc bytes=some (decoded,tail) := by
  simp only [decodeErrorScalar,existing]

theorem error_status_sign_extend : decodeErrorScalar 0 [0x48,0x63,0xfd]=
    some (⟨3,regular .W64 (.movsx (w' := .W32) (reg .rdi .W64) (reg .rbp .W32))⟩,[]) := by rfl

end Mochi.Machine.Mread
