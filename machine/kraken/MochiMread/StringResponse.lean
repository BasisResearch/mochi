import MochiMread.StringReset

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A positive partial write executes all six ordinary retry instructions before the next syscall. -/
theorem put_string_partial_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [101,104,106,109,112,96] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (shortWrite : data.regs.rax.toNat < data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := data.regs.rdi
          rsi := data.regs.rsi+data.regs.rax
          rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+99⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+101⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have remains : data.regs.rdx.toBitVec-data.regs.rax.toBitVec ≠ 0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.rdx.toNat=data.regs.rax.toNat at numbers
    omega
  apply put_string_response_exec execute executor data base stop (fuel+4) post code
    ⟨outside 101 (by decide),outside 104 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec putStringBytes := by simpa only [testMemory] using code
  apply put_string_retry_exec execute executor tested base stop (fuel+1) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec putStringBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_string_number_exec execute executor advanced base stop fuel post advancedCode (outside 96 (by decide))
  intro numbered numberMemory numberVectors numberRegisters
  apply resume
  · exact numberMemory.trans (advanceMemory.trans testMemory)
  · exact numberVectors.trans (advanceVectors.trans testVectors)
  · rw [numberRegisters,advanceRegisters,testRegisters]


/-- A final positive write resets the count and index before the shared insertion tail. -/
theorem put_string_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [101,104,106,109,112,114,116,121] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0,rdx := 1,rsi := data.regs.rsi+data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+55⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+101⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have zero : data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 := by
    simp only [allWritten,BitVec.sub_self]
  apply put_string_response_exec execute executor data base stop (fuel+6) post code
    ⟨outside 101 (by decide),outside 104 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec putStringBytes := by
    simpa only [testMemory] using code
  apply put_string_retry_exec execute executor tested base stop (fuel+3) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,zero,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec putStringBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_string_reset_exec execute executor advanced base stop fuel post advancedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro finished finalMemory finalVectors finalRegisters
  apply resume
  · exact finalMemory.trans (advanceMemory.trans testMemory)
  · exact finalVectors.trans (advanceVectors.trans testVectors)
  · rw [finalRegisters,advanceRegisters,testRegisters]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_partial_response_exec
#print axioms Mochi.Machine.Mread.put_string_final_response_exec
