module

public import MochiMmap.DecodeE
public import MochiMmap.Machine
import all Kraken.X64.Semantics

@[expose] public section
namespace Mochi.Machine.Mmap

/-- The three VEX.128 operations emitted by GCC for the scalar-array header.
Execution assumes CPU and OS AVX support and ordinary valid RAM access. -/
inductive VectorOperation where
  | movq (destination : RegMm) (source : Reg64)
  | unpackLowQ (destination first second : RegMm)
  | store128 (destination : AddrExpr) (source : RegMm)
  deriving Repr, DecidableEq

structure VectorDecoded where
  size : Nat
  operation : VectorOperation
  deriving Repr, DecidableEq

/-- VEX register writes clear the upper destination bits through Kraken's
existing setAvxReg operation. The low quadwords retain source operand order. -/
def vectorInstruction (decoded : VectorDecoded) (s : MachineState) : Effects :=
  let p : Std.Rco Int64 := ⟨s.pc,s.pc+.ofNat decoded.size⟩
  let next := fun d => Effects.done ⟨d,p.upper⟩
  .require_exec_access p fun _ =>
    match decoded.operation with
    | .movq destination source =>
        next (s.data.setAvxReg (.xmm destination) ((s.data.regs.get64 source).setWidth 128))
    | .unpackLowQ destination first second =>
        let low : BitVec 64 := (s.data.zmms.get (.xmm first)).take 64
        let high : BitVec 64 := (s.data.zmms.get (.xmm second)).take 64
        next (s.data.setAvxReg (.xmm destination) (high ++ low))
    | .store128 destination source =>
        @MachineData.setAvx .W128 ⟨fun _ => -1⟩ ⟨.W64⟩ s.data (.mem destination)
          (s.data.zmms.get (.xmm source)) p next false

/-- The unaligned integer store has exactly the pinned bit-copy store effects. -/
theorem vector_store_eq (s : MachineState) (size : Nat) (address : AddrExpr) (source : RegMm) :
    vectorInstruction ⟨size,.store128 address source⟩ s =
      instruction ⟨size,.instruction (.avx .W64 .W128
        (.vmovups (.mem address) (.avx (.xmm source))))⟩ s := by
  rfl

end Mochi.Machine.Mmap
