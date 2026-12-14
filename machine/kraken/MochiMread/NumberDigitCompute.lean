import MochiMread.NumberRemainder

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted native subtraction retains the exact decimal digit bits. -/
theorem number_native_remainder_bits (value : UInt64) :
    value.toBitVec-((value.toNat/10).toUInt64).toBitVec*10#64=
      BitVec.ofNat 64 (value.toNat%10) := by
  simpa only [Nat.toUInt64_eq,UInt64.toBitVec_ofNat',
    show BitVec.ofNat 64 value.toNat=value.toBitVec by simp] using
    number_remainder_word value.toNat

/-- Eleven actual digit-generation instructions compute the quotient, ASCII digit and next index. -/
theorem put_number_digit_compute_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [80,83,87,90,93,97,101,104,107,109,112] →
      base+Int64.ofNat offset ≠ stop)
    (constant : data.regs.r9=14757395258967641293)
    (counter : data.regs.rsi.toNat < 20)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := UInt64.ofNat (data.regs.rdi.toNat%10+48)
          rcx := data.regs.rsi
          rsi := data.regs.rsi+1
          rdx := (data.regs.rdi.toNat/10).toUInt64
          r8 := data.regs.r8+1 } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel ⟨current,base+115⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+11) ⟨data,base+80⟩ := by
  apply put_number_digit_prefix_exec _ number_scalar_executor data base stop (fuel+9) post code
    ⟨outside 80 (by decide),outside 83 (by decide)⟩
  intro prefixed prefixMemory prefixVectors prefixRegisters
  have prefixCode : BytesAt prefixed.dmem base.toBitVec putNumberBytes := by
    simpa only [prefixMemory] using code
  apply put_number_quotient_exec prefixed base stop (fuel+6) post prefixCode
    (fun offset member => outside offset (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega))
    (by simpa only [prefixRegisters] using constant)
  intro quotient quotientMemory quotientVectors quotientRegisters
  have quotientCode : BytesAt quotient.dmem base.toBitVec putNumberBytes := by
    simpa only [quotientMemory,prefixMemory] using code
  apply put_number_remainder_exec _ number_scalar_executor quotient base stop (fuel+3) post
    quotientCode (fun offset member => outside offset (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega))
  intro remainder remainderMemory remainderVectors remainderRegisters
  have remainderCode : BytesAt remainder.dmem base.toBitVec putNumberBytes := by
    simpa only [remainderMemory,quotientMemory,prefixMemory] using code
  apply put_number_digit_values_exec _ number_scalar_executor remainder base stop fuel post
    remainderCode (fun offset member => outside offset (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega))
  intro current memory vectors registers
  apply resume
  · exact memory.trans (remainderMemory.trans (quotientMemory.trans prefixMemory))
  · exact vectors.trans (remainderVectors.trans (quotientVectors.trans prefixVectors))
  · simp only [registers,remainderRegisters,quotientRegisters,prefixRegisters]
    rw [number_native_remainder_bits,BitVec.setWidth_ofNat_of_le (by decide),number_ascii_word _ (by omega),
      number_counter_move _ counter,number_counter_increment _ counter]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_native_remainder_bits
#print axioms Mochi.Machine.Mread.put_number_digit_compute_exec
