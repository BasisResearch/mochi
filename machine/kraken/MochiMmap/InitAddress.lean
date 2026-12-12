import MochiMmap.Rel32
import MochiMmap.Rules
namespace Mochi.Machine.Mmap
@[simp] theorem rip_address (rs : Reg64s) (p : Std.Rco Int64) (disp : Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ ⟨some .rip,none,.int64 disp⟩ rs p) =
      (p.upper+disp).toBitVec := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.ofInt_add,Int64.toBitVec_add]
end Mochi.Machine.Mmap
