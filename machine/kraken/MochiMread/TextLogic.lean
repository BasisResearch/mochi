import MochiMread.TextDecode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The two emitted sign-extended OR immediates reuse the pinned 32-bit OR operation. -/
def textOrImmediate : List UInt8 → Option (Decoded × List UInt8)
  | 0x83::0xc8::0xc0::tail => some
      (⟨3,regular .W32 (.or (reg .rax .W32) (.imm (.int64 (-64))))⟩,tail)
  | 0x83::0xc8::0x80::tail => some
      (⟨3,regular .W32 (.or (reg .rax .W32) (.imm (.int64 (-128))))⟩,tail)
  | _ => none

def decodeTextLogic (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeTextScalar pc bytes with
  | some result => some result
  | none => textOrImmediate bytes

theorem text_logic_existing {pc : Int64} {bytes tail : List UInt8} {decoded : Decoded}
    (existing : decodeTextScalar pc bytes=some (decoded,tail)) :
    decodeTextLogic pc bytes=some (decoded,tail) := by
  simp only [decodeTextLogic,existing]

theorem text_or_lead_decodes : decodeTextLogic 0 [0x83,0xc8,0xc0]=
    some (⟨3,regular .W32 (.or (reg .rax .W32) (.imm (.int64 (-64))))⟩,[]) := rfl

theorem text_or_continuation_decodes : decodeTextLogic 0 [0x83,0xc8,0x80]=
    some (⟨3,regular .W32 (.or (reg .rax .W32) (.imm (.int64 (-128))))⟩,[]) := rfl

theorem text_or_reject_width : textOrImmediate [0x80,0xc8,0xc0]=none := rfl

theorem text_or_reject_register : textOrImmediate [0x83,0xc9,0xc0]=none := rfl

theorem text_or_reject_group : textOrImmediate [0x83,0xc0,0xc0]=none := rfl

end Mochi.Machine.Mread
