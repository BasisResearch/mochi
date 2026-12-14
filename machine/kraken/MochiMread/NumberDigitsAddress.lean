import MochiMread.NumberQuotient
import MochiMread.ParseDigit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

/-- The existing LEA address lemma also computes five times the numeric quotient register. -/
theorem number_times_five_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := some (.reg .rdx),idx := some ⟨.rdx,.W32⟩,disp := .int64 0} registers position)=
      registers.rdx.toBitVec+registers.rdx.toBitVec*4#64 := by
  simpa only [AddrExpr.interp,ConstExpr.interp,Reg64s.get64] using
    parser_times_five_address {registers with rsi := registers.rdx} position

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_times_five_address
