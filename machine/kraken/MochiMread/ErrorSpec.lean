import MochiMread.ErrorStringSmall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The fixed diagnostic bytes in the captured reader's read-only data. -/
def errorDiagnosticBytes : List UInt8 := [
  0x6d, 0x72, 0x65, 0x61, 0x64, 0x3a, 0x20, 0x74, 0x61, 0x62, 0x6c, 0x65, 0x20, 0x64, 0x61, 0x6d,
  0x61, 0x67, 0x65, 0x64, 0x3b, 0x20, 0x72, 0x75, 0x6e, 0x20, 0x60, 0x6d, 0x6f, 0x63, 0x68, 0x69,
  0x20, 0x6d, 0x69, 0x72, 0x72, 0x6f, 0x72, 0x20, 0x44, 0x49, 0x52, 0x20, 0x2d, 0x2d, 0x76, 0x65,
  0x72, 0x69, 0x66, 0x79, 0x60
]

theorem error_diagnostic_spec :
    errorDiagnosticBytes=Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList := by
  rw [Mochi.Impl.BA.toList_eq]
  decide

theorem error_diagnostic_length : errorDiagnosticBytes.length=53 := rfl

theorem error_diagnostic_nonzero : ∀ byte, byte ∈ errorDiagnosticBytes → byte≠0 := by decide

theorem error_diagnostic_line_fits : errorDiagnosticBytes.length+1≤65536 := by decide

/-- The unchanged reader reports status4 and its message while retaining stdout. -/
theorem error_damaged_spec (α : Type) (output : ByteArray) :
    (Mochi.Disk.R2.Read.damaged (α := α)).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := rfl

end Mochi.Machine.Mread
