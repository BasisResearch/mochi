import MochiMread.TextBitTest

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The emitted byte shift reuses the pinned eight-bit SHR operation. -/
def textByteShift : List UInt8 → Option (Decoded × List UInt8)
  | 0xc0::0xe8::0x06::tail => some
      (⟨3,regular .W8 (.shr (reg .rax .W8) (.imm8 (.int64 6)))⟩,tail)
  | _ => none

/-- Extend unsupported byte encodings while retaining every preceding scalar decoding result. -/
def decodeTextScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeErrorScalar pc bytes with
  | some result => some result
  | none => textByteShift bytes

theorem text_decode_existing {pc : Int64} {bytes tail : List UInt8} {decoded : Decoded}
    (existing : decodeErrorScalar pc bytes=some (decoded,tail)) :
    decodeTextScalar pc bytes=some (decoded,tail) := by
  simp only [decodeTextScalar,existing]

theorem text_shift_decodes : decodeTextScalar 0 [0xc0,0xe8,0x06]=
    some (⟨3,regular .W8 (.shr (reg .rax .W8) (.imm8 (.int64 6)))⟩,[]) := rfl

theorem text_shift_reject_width : textByteShift [0xc1,0xe8,0x06]=none := rfl

theorem text_shift_reject_register : textByteShift [0xc0,0xe9,0x06]=none := rfl

theorem text_shift_reject_operation : textByteShift [0xc0,0xe0,0x06]=none := rfl

theorem text_shift_reject_count : textByteShift [0xc0,0xe8,0x07]=none := rfl

end Mochi.Machine.Mread
