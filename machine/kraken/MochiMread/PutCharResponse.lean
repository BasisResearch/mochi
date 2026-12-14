import MochiMread.PutCharFinish

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A positive partial write executes all six ordinary retry instructions before the next syscall. -/
theorem put_char_partial_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [69,72,74,77,80,64] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (shortWrite : data.regs.rax.toNat < data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := data.regs.rdi
          rsi := data.regs.rsi+data.regs.rax
          rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+67⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+69⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have remains : data.regs.rdx.toBitVec-data.regs.rax.toBitVec ≠ 0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.rdx.toNat=data.regs.rax.toNat at numbers
    omega
  apply put_char_response_exec execute executor data base stop (fuel+4) post code
    ⟨outside 69 (by decide),outside 72 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec putCharBytes := by simpa only [testMemory] using code
  apply put_char_retry_exec execute executor tested base stop (fuel+1) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec putCharBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply put_char_number_exec execute executor advanced base stop fuel post advancedCode (outside 64 (by decide))
  intro numbered numberMemory numberVectors numberRegisters
  apply resume
  · exact numberMemory.trans (advanceMemory.trans testMemory)
  · exact numberVectors.trans (advanceVectors.trans testVectors)
  · rw [numberRegisters,advanceRegisters,testRegisters]


/-- A final positive write follows all nine actual instructions through character insertion and RET. -/
theorem put_char_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (byte : UInt8) (oldByte oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [69,72,74,77,80,82,87,91,98] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (pointer : data.regs.r8=UInt64.ofBitVec (base+2121216).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem (base+2121216).toBitVec 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some oldCount)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result {data with dmem := putCharMemory data.dmem base 0 byte} 1)
      9 ⟨data,base+69⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have zero : data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 := by
    simp only [allWritten,BitVec.sub_self]
  apply put_char_response_exec execute executor data base stop 7 _ code
    ⟨outside 69 (by decide),outside 72 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec putCharBytes := by simpa only [testMemory] using code
  apply put_char_retry_exec execute executor tested base stop 4 _ testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,zero,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec putCharBytes := by
    simpa only [advanceMemory,testMemory] using code
  have advancedStack : ∀ index, index < 8 → owned (advanced.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [advanceRegisters,testRegisters] using stackOwned
  have advancedReturn : Mem.loadInt advanced.dmem advanced.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [advanceMemory,testMemory,advanceRegisters,testRegisters] using returnWord
  have finished := put_char_full_finish_exec execute executor owned advanced base stop byte oldByte oldCount
    advancedCode codeOwned advancedStack byteDisjoint countDisjoint (fun offset member => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      rcases member with rfl | rfl | rfl | rfl <;> simp))
    (by simpa only [advanceRegisters,testRegisters] using pointer)
    (by simp [advanceRegisters,testRegisters,allWritten])
    (by simpa only [advanceRegisters,testRegisters] using character)
    (by simpa only [advanceMemory,testMemory] using byteSlot)
    (by simpa only [advanceMemory,testMemory] using countSlot) advancedReturn
  apply runsWith_post_mono (fun final result => ?_) finished
  simpa only [U8Result,advanceMemory,testMemory,advanceVectors,testVectors,advanceRegisters,testRegisters] using result

end Mochi.Machine.Mread.Syscall
