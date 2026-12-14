import MochiMread.NumberIterationWorld
import MochiMread.NumberRepresentationLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The actual code and selected caller RAM are separated from the twenty native scratch slots. -/
structure NumberGenResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base : Int64) (scratch : BitVec 64) : Prop where
  code : BytesAt caller.dmem base.toBitVec putNumberBytes
  codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  separate : ∀ address, owned address → ∀ index, index < 20 →
    address ≠ scratch+BitVec.ofNat 64 index

/-- The digit loop represents an exact already-written prefix and remaining original Lean decimal output. -/
structure NumberGenInput (owned : BitVec 64 → Prop) (caller : MachineData) (scratch : BitVec 64)
    (written : List UInt8) (value : Nat) (data : MachineData) : Prop where
  frame : StringFrame owned caller data
  mapped : ∀ index, index < 20 → ∃ byte, data.dmem.get? (scratch+BitVec.ofNat 64 index)=some byte
  bytes : BytesAt data.dmem scratch written
  currentValue : data.regs.rdi.toNat=value
  counter : data.regs.rsi.toNat=written.length
  pointer : data.regs.r8.toBitVec=scratch+BitVec.ofNat 64 written.length
  constant : data.regs.r9=14757395258967641293
  capacity : written.length+(toString value).toUTF8.size ≤ 20

theorem NumberGenInput.short {owned caller scratch written value data}
    (input : NumberGenInput owned caller scratch written value data) : written.length < 20 := by
  have positive := number_repr_positive value
  have capacity := input.capacity
  omega

theorem NumberGenInput.valueBound {owned caller scratch written value data}
    (input : NumberGenInput owned caller scratch written value data) : value < 2^64 := by
  have bounded : data.regs.rdi.toNat < 2^64 := data.regs.rdi.toBitVec.isLt
  rw [input.currentValue] at bounded
  exact bounded

theorem NumberGenResources.currentCode {owned caller base scratch written value data}
    (resources : NumberGenResources owned caller base scratch)
    (input : NumberGenInput owned caller scratch written value data) :
    BytesAt data.dmem base.toBitVec putNumberBytes :=
  bytesAt_frame input.frame.memory resources.codeOwned resources.code

/-- A complete native digit iteration appends precisely its decimal remainder to the scratch prefix. -/
theorem NumberGenInput.appendedBytes {owned caller scratch written value before after}
    (input : NumberGenInput owned caller scratch written value before)
    (step : NumberDigitStep owned before after) :
    BytesAt after.dmem scratch (written++[(value%10+48).toUInt8]) := by
  rw [step.memory,input.pointer,input.currentValue]
  exact number_digit_append before.dmem scratch written (value%10+48).toUInt8 input.short input.bytes

/-- The native index increment is the natural successor of the represented prefix length. -/
theorem NumberGenInput.nextCount {owned caller scratch written value before after}
    (input : NumberGenInput owned caller scratch written value before)
    (step : NumberDigitStep owned before after) : after.regs.rsi.toNat=written.length+1 := by
  simp only [step.registers,UInt64.toNat_add,show (1 : UInt64).toNat=1 by rfl,input.counter]
  exact Nat.mod_eq_of_lt (by have short := input.short; omega)

/-- All input resources are retained when the actual back edge selects the next quotient. -/
theorem NumberGenInput.next {owned caller scratch written value before after}
    (input : NumberGenInput owned caller scratch written value before)
    (step : NumberDigitStep owned before after) (continued : 10 ≤ value) :
    NumberGenInput owned caller scratch (written++[(value%10+48).toUInt8]) (value/10) after := by
  refine ⟨step.callerFrame input.frame,?_,input.appendedBytes step,?_,?_,?_,?_,?_⟩
  · rw [step.memory,input.pointer,input.currentValue]
    exact number_digit_scratch_mapped before.dmem scratch (value%10+48).toUInt8
      written.length input.short input.mapped
  · simp only [step.registers,input.currentValue,Nat.toUInt64_eq,UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by have bounded := input.valueBound; omega)
  · simpa only [List.length_append,List.length_singleton] using input.nextCount step
  · simp only [step.registers,List.length_append,List.length_singleton]
    change before.regs.r8.toBitVec+1#64=scratch+BitVec.ofNat 64 (written.length+1)
    rw [input.pointer,BitVec.ofNat_add]
    simp only [show BitVec.ofNat 64 1=1#64 by rfl,BitVec.add_assoc]
  · simpa only [step.registers] using input.constant
  · have capacity := input.capacity
    rw [number_large_size value continued] at capacity
    simp only [List.length_append,List.length_singleton]
    omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberGenInput.short
#print axioms Mochi.Machine.Mread.NumberGenInput.valueBound
#print axioms Mochi.Machine.Mread.NumberGenResources.currentCode
#print axioms Mochi.Machine.Mread.NumberGenInput.appendedBytes
#print axioms Mochi.Machine.Mread.NumberGenInput.nextCount
#print axioms Mochi.Machine.Mread.NumberGenInput.next
