import MochiMread.NumberGenerationState

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The real scratch array holds the complete reversed Lean representation and its final native index. -/
structure NumberGenerated (owned : BitVec 64 → Prop) (caller : MachineData) (scratch : BitVec 64)
    (expected : List UInt8) (data : MachineData) : Prop where
  frame : StringFrame owned caller data
  bytes : BytesAt data.dmem scratch expected
  bounded : expected.length ≤ 20
  nonempty : 0 < expected.length
  counter : data.regs.rsi.toNat=expected.length
  lastIndex : data.regs.rcx.toNat+1=expected.length

/-- Every native digit-generation loop terminates with the exact reversed original decimal representation. -/
theorem put_number_generate_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base : Int64) (scratch : BitVec 64) (resources : NumberGenResources owned caller base scratch)
    (world : ProcessWorld) (live : world.status=none) (expected : List UInt8) :
    ∀ value written (data : MachineData), NumberGenInput owned caller scratch written value data →
      written++(toString value).toUTF8.toList.reverse=expected →
      Eventually numberMachine
        (fun final => final.cpu.pc=base+131 ∧ final.world=world ∧
          NumberGenerated owned caller scratch expected final.cpu.data) ⟨⟨data,base+80⟩,world⟩ := by
  intro value
  induction value using Nat.strongRecOn with
  | ind value induction =>
    intro written data input represented
    obtain ⟨old,readable⟩ := input.mapped written.length input.short
    have writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (old.toNat : Int) := by
      rw [input.pointer,Mem.loadInt_one,readable]
      rfl
    have consumed := put_number_digit_world owned data base world live (old.toNat : Int)
      (resources.currentCode input) resources.codeOwned (by
        intro address member
        rw [input.pointer]
        exact resources.separate address member written.length input.short)
      writable input.constant (by rw [input.counter]; exact input.short)
    apply eventually_trans numberMachine _ _ _ consumed
    rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,sameWorld,step⟩
    dsimp only at position sameWorld step
    subst currentWorld
    rw [input.currentValue] at position
    by_cases small : value < 10
    · simp only [small,↓reduceIte] at position
      subst pc
      apply Eventually.done
      refine ⟨rfl,rfl,step.callerFrame input.frame,?_,?_,?_,?_,?_⟩
      · have expectedBytes : expected=written++[(value%10+48).toUInt8] := by
          rw [←represented,number_small_reverse value small]
        rw [expectedBytes]
        exact input.appendedBytes step
      · have short := input.short
        rw [←represented,number_small_reverse value small,List.length_append,List.length_singleton]
        omega
      · rw [←represented,number_small_reverse value small,List.length_append,List.length_singleton]
        omega
      · rw [←represented,number_small_reverse value small,List.length_append,List.length_singleton]
        exact input.nextCount step
      · rw [←represented,number_small_reverse value small,List.length_append,List.length_singleton]
        simpa only [step.registers,input.counter]
    · have continued : 10 ≤ value := by omega
      simp only [small,↓reduceIte] at position
      subst pc
      apply induction (value/10) (number_quotient_progress value continued).2
        (written++[(value%10+48).toUInt8]) current (input.next step continued)
      rw [←represented,number_large_reverse value continued]
      simp only [List.append_assoc,List.singleton_append]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_generate_world
