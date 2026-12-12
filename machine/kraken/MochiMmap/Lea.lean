import MochiMmap.InitAddress
import MochiMmap.Executor

namespace Mochi.Machine.Mmap

/-- A 64-bit LEA has one exact continuation through the pinned instruction
semantics. Keeping its address expression explicit avoids repeated expansion
of signed address arithmetic in composed blocks. -/
theorem lea64_all (d : MachineData) (pc : Int64) (size : Nat)
    (register : Reg64) (address : AddrExpr) (post : MachineState → Prop) :
    (instruction ⟨size,regular .W64 (.lea (.low register .W64) address)⟩
      ⟨d,pc⟩).All post =
      post ⟨d.setReg (.low register .W64)
        ((@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ address d.regs
          ⟨pc,pc+.ofNat size⟩).zeroExtend 64),pc+.ofNat size⟩ := by
  rfl

end Mochi.Machine.Mmap
