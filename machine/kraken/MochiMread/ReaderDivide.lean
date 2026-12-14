import MochiMread.RowsCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The register-only 64-bit unsigned divide form used by the captured reader. -/
structure Divide64Decoded where
  size : Nat
  source : Reg64
  deriving Repr,DecidableEq

def decodeDivide64 (bytes : List UInt8) : Option (Divide64Decoded × List UInt8) := do
  let (fields,rest) ← prefixes bytes
  let 0xf7::modrm::tail := rest | none
  if fields.op16 ∨ fields.width ≠ .W64 ∨ fields.r ≠ 0 ∨ modrm.toNat/64 ≠ 3 ∨
      modrm.toNat/8%8 ≠ 6 then none else do
    let source ← extendedReg (modrm.toNat%8) fields.b
    let size := fields.size+2
    if 0 < size ∧ size ≤ 15 ∧ size ≤ bytes.length ∧ bytes.drop size=tail then
      some (⟨size,source⟩,tail) else none

def divide64Instruction (decoded : Divide64Decoded) (state : MachineState) : Effects :=
  let position : Std.Rco Int64 := ⟨state.pc,state.pc+.ofNat decoded.size⟩
  .require_exec_access position fun _ =>
    let divisor := (state.data.regs.get64 decoded.source).toNat
    let dividend := state.data.regs.rdx.toNat*2^64+state.data.regs.rax.toNat
    if divisor=0 ∨ 2^64 ≤ dividend/divisor then
      .unimplemented "integer divide error"
    else .undefined fun status : StatusFlags => .done
      ⟨{state.data with regs := {state.data.regs with
          rax := (dividend/divisor).toUInt64
          rdx := (dividend%divisor).toUInt64},status},position.upper⟩

theorem divide64_decodes : decodeDivide64 [0x48,0xf7,0xf1]=some (⟨3,.rcx⟩,[]) := by rfl

theorem divide64_reject_group : decodeDivide64 [0x48,0xf7,0xe1]=none := by rfl

theorem divide64_reject_width : decodeDivide64 [0xf7,0xf1]=none := by rfl

theorem divide64_reject_memory : decodeDivide64 [0x48,0xf7,0x31]=none := by rfl

theorem divide64_low_dividend (data : MachineData) (pc : Int64) (size : Nat) (source : Reg64)
    (highZero : data.regs.rdx=0) (positive : 0 < (data.regs.get64 source).toNat) :
    divide64Instruction ⟨size,source⟩ ⟨data,pc⟩=
      .require_exec_access ⟨pc,pc+.ofNat size⟩ (fun _ =>
        .undefined fun status : StatusFlags => .done
          ⟨{data with regs := {data.regs with
              rax := (data.regs.rax.toNat/(data.regs.get64 source).toNat).toUInt64
              rdx := (data.regs.rax.toNat%(data.regs.get64 source).toNat).toUInt64},status},
            pc+.ofNat size⟩) := by
  have quotientBound : data.regs.rax.toNat/(data.regs.get64 source).toNat < 2^64 := by
    have originalBound := data.regs.rax.toBitVec.isLt
    have quotientSmall := Nat.div_le_self data.regs.rax.toNat (data.regs.get64 source).toNat
    simpa only [UInt64.toNat_toBitVec] using Nat.lt_of_le_of_lt quotientSmall originalBound
  simp only [divide64Instruction,highZero,show (0 : UInt64).toNat=0 by rfl,Nat.zero_mul,Nat.zero_add,
    show ¬(data.regs.get64 source).toNat=0 by omega,show ¬2^64 ≤ data.regs.rax.toNat/(data.regs.get64 source).toNat by omega,
    or_self,↓reduceIte]

theorem divide64_quotient_value (low divisor : UInt64) (positive : 0 < divisor.toNat) :
    (low.toNat/divisor.toNat).toUInt64.toNat=low.toNat/divisor.toNat := by
  rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have originalBound := low.toBitVec.isLt
  have quotientSmall := Nat.div_le_self low.toNat divisor.toNat
  simpa only [UInt64.toNat_toBitVec] using Nat.lt_of_le_of_lt quotientSmall originalBound

theorem divide64_remainder_value (low divisor : UInt64) (positive : 0 < divisor.toNat) :
    (low.toNat%divisor.toNat).toUInt64.toNat=low.toNat%divisor.toNat := by
  rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have divisorBound := divisor.toBitVec.isLt
  have remainderSmall := Nat.mod_lt low.toNat positive
  simpa only [UInt64.toNat_toBitVec] using Nat.lt_trans remainderSmall divisorBound

end Mochi.Machine.Mread
