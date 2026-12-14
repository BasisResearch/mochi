import MochiMmap.VectorFetch
import MochiMmap.Rules
import MochiMmap.EqHeader
import MochiMmap.MemoryReadable
import MochiMmap.MemcpyRuntime
import MochiMmap.MapHeaderQwords
import MochiMmap.SliceCopyMemory
import MochiMmap.StoreByte
import Kraken.X64.Semantics

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

inductive FillVectorOperation where
  | moveDword (destination : RegMm) (source : Reg64)
  | broadcastByte256 (destination source : RegMm)
  | store256 (destination : AddrExpr) (source : RegMm)
  | clearUpper
  deriving Repr, DecidableEq

structure FillVectorDecoded where
  size : Nat
  operation : FillVectorOperation
  deriving Repr, DecidableEq

def lowVexRegister (register : RegMm) : Bool :=
  match register with
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => true
  | _ => false

def clearUpperVectors (registers : RegZmms) : RegZmms :=
  { registers with
    zmm0 := (registers.zmm0.take 128).setWidth 512
    zmm1 := (registers.zmm1.take 128).setWidth 512
    zmm2 := (registers.zmm2.take 128).setWidth 512
    zmm3 := (registers.zmm3.take 128).setWidth 512
    zmm4 := (registers.zmm4.take 128).setWidth 512
    zmm5 := (registers.zmm5.take 128).setWidth 512
    zmm6 := (registers.zmm6.take 128).setWidth 512
    zmm7 := (registers.zmm7.take 128).setWidth 512
    zmm8 := (registers.zmm8.take 128).setWidth 512
    zmm9 := (registers.zmm9.take 128).setWidth 512
    zmm10 := (registers.zmm10.take 128).setWidth 512
    zmm11 := (registers.zmm11.take 128).setWidth 512
    zmm12 := (registers.zmm12.take 128).setWidth 512
    zmm13 := (registers.zmm13.take 128).setWidth 512
    zmm14 := (registers.zmm14.take 128).setWidth 512
    zmm15 := (registers.zmm15.take 128).setWidth 512 }

def fillVectorInstruction (decoded : FillVectorDecoded) (state : MachineState) : Effects :=
  let position : Std.Rco Int64 := ⟨state.pc,state.pc+.ofNat decoded.size⟩
  let next := fun data => Effects.done ⟨data,position.upper⟩
  .require_exec_access position fun _ =>
    match decoded.operation with
    | .moveDword destination source =>
        next (state.data.setAvxReg (.xmm destination)
          (((state.data.regs.get64 source).take 32).setWidth 128))
    | .broadcastByte256 destination source =>
        let byte := (state.data.zmms.get (.xmm source)).take 8
        next (state.data.setAvxReg (.ymm destination) (byte.replicate 32))
    | .store256 destination source =>
        @MachineData.setAvx .W256 ⟨fun _ => -1⟩ ⟨.W64⟩ state.data (.mem destination)
          (state.data.zmms.get (.ymm source)) position next false
    | .clearUpper => next {state.data with zmms := clearUpperVectors state.data.zmms}

theorem fill_vector_store_eq (state : MachineState) (size : Nat) (address : AddrExpr) (source : RegMm) :
    fillVectorInstruction ⟨size,.store256 address source⟩ state=
      instruction ⟨size,.instruction (.avx .W64 .W256
        (.vmovups (.mem address) (.avx (.ymm source))))⟩ state := by
  rfl


theorem clear_upper_register (registers : RegZmms) (register : RegMm) :
    (clearUpperVectors registers).get512 register=
      if lowVexRegister register then ((registers.get512 register).take 128).setWidth 512
      else registers.get512 register := by
  cases register <;> rfl


theorem clear_upper_low (registers : RegZmms) (register : RegMm) :
    ((clearUpperVectors registers).get512 register).take 128=(registers.get512 register).take 128 := by
  rw [clear_upper_register]
  split
  · unfold BitVec.take
    rw [BitVec.extractLsb'_setWidth_of_le (by decide), BitVec.extractLsb'_eq_self]
  · rfl


theorem clear_upper_high (registers : RegZmms) (register : RegMm) (index : Nat)
    (active : lowVexRegister register=true) (high : 128 ≤ index) :
    ((clearUpperVectors registers).get512 register).getLsbD index=false := by
  rw [clear_upper_register]
  simp only [active, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.take,
    BitVec.getLsbD_extractLsb', show ¬ index < 128 by omega,
    decide_false, Bool.false_and, Bool.and_false]

theorem clear_upper_high_bank (registers : RegZmms) (register : RegMm)
    (highBank : lowVexRegister register=false) :
    (clearUpperVectors registers).get512 register=registers.get512 register := by
  rw [clear_upper_register]
  simp only [highBank, Bool.false_eq_true, ↓reduceIte]

theorem fill_move_dword_byte (value : BitVec 64) :
    ((value.take 32).setWidth 128).take 8=value.take 8 := by
  unfold BitVec.take
  rw [BitVec.extractLsb'_setWidth_of_le (by decide),
    BitVec.extractLsb'_extractLsb'_of_le (by decide)]


attribute [local irreducible] BitVec.replicate

theorem replicate_byte_chunk (byte : BitVec 8) (count index : Nat) (bounded : index < count) :
    (byte.replicate count).extractLsb' (8*index) 8=byte := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_replicate]
  simp only [small, decide_true, Bool.true_and,
    show 8*index+bit < 8*count by omega,
    Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt small]

theorem fill_broadcast_byte (byte : BitVec 8) (index : Nat) (bounded : index < 32) :
    (byte.replicate 32).extractLsb' (8*index) 8=byte := by
  exact replicate_byte_chunk byte 32 index bounded

end Mochi.Machine.Mread
