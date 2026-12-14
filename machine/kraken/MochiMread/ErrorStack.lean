import MochiMread.ErrorPrologueMoves

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The four native scratch words occupy separate windows below the original stack pointer. -/
theorem error_stack_window (stack : BitVec 64) (offset : Nat) (member : offset ∈ [8,16,24,32]) :
    stack-BitVec.ofNat 64 offset=stack-32#64+BitVec.ofNat 64 (32-offset) := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc] <;> rfl

/-- Distinct eight-byte native stack words have no shared byte, including at wrapped word addresses. -/
theorem error_stack_slots_ne (stack : BitVec 64) (first last : Nat)
    (firstMember : first ∈ [8,16,24,32]) (lastMember : last ∈ [8,16,24,32]) (different : first≠last)
    (i j : Nat) (iBound : i<8) (jBound : j<8) :
    stack-BitVec.ofNat 64 first+BitVec.ofNat 64 i≠stack-BitVec.ofNat 64 last+BitVec.ofNat 64 j := by
  intro equal
  rw [error_stack_window stack first firstMember,error_stack_window stack last lastMember] at equal
  have addresses : (stack-32#64)+BitVec.ofNat 64 (32-first+i)=
      (stack-32#64)+BitVec.ofNat 64 (32-last+j) := by
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using equal
  have offsets := (BitVec.add_right_inj (stack-32#64)).mp addresses
  have numbers := congrArg BitVec.toNat offsets
  change (32-first+i)%2^64=(32-last+j)%2^64 at numbers
  have firstFits : 32-first+i<2^64 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at firstMember
    omega
  have lastFits : 32-last+j<2^64 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at lastMember
    omega
  rw [Nat.mod_eq_of_lt firstFits,Nat.mod_eq_of_lt lastFits] at numbers
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at firstMember lastMember
  omega

/-- The existing native stack store retains any separated readable word. -/
theorem error_stack_load_frame (data : MachineData) (saved : Int64) (address : BitVec 64)
    (separate : ∀ i, i<8 → ∀ j, j<8 →
      address+BitVec.ofNat 64 i≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) :
    Mem.loadInt (nearCallData data saved).dmem address 8=Mem.loadInt data.dmem address 8 := by
  have frame := nearCallData_memory
    (fun p => ∃ i : Nat, i<8 ∧ p=address+BitVec.ofNat 64 i) data saved (by
      rintro p ⟨i,bounded,rfl⟩ j jBound
      exact separate i bounded j jBound)
  apply Mem.loadInt_congr
  intro i bounded
  exact frame _ ⟨i,bounded,rfl⟩

/-- Saving a register retains every later lower native stack slot. -/
theorem error_push_lower_load (data : MachineData) (saved : Int64) (offset : Nat)
    (lower : 16≤offset) (bounded : offset≤64) :
    Mem.loadInt (nearCallData data saved).dmem
      (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=
      Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8 := by
  apply error_stack_load_frame
  intro i iBound j jBound
  exact stack_words_disjoint data.regs.rsp.toBitVec offset 8 i j
    bounded (by decide) iBound jBound (Or.inr (by omega))

end Mochi.Machine.Mread
