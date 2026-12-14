import MochiMread.NumberCommit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- One nonfull insertion performs both exact stores and decrements the source pointer. -/
theorem put_number_insert_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (byte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [168,171,175,179,183] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536)
    (countRegister : data.regs.rdx=length)
    (bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121488).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some oldCount)
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+272) length byte →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := length
          rdx := length+1
          r8 := data.regs.r8-1 } →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+190⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+168⟩ := by
  apply put_number_advance_exec execute executor data base stop (fuel+2) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro advanced advancedMemory advancedVectors advancedRegs
  have advancedCode : BytesAt advanced.dmem base.toBitVec putNumberBytes := by
    rw [advancedMemory]
    exact code
  apply put_number_commit_exec execute executor owned advanced base stop length byte
    oldByte oldCount fuel post advancedCode codeOwned
    byteDisjoint countDisjoint (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) shortBuffer
    (by rw [advancedRegs,countRegister])
    (by rw [advancedRegs,countRegister])
    (by simpa only [advancedRegs] using bufferRegister)
    (by simpa only [advancedRegs] using character)
    (by simpa only [advancedMemory] using byteSlot)
    (by simpa only [advancedMemory] using countSlot)
  intro finished finishedMemory finishedVectors finishedRegs finishedFrame
  apply resume
  · simpa only [advancedMemory] using finishedMemory
  · exact finishedVectors.trans advancedVectors
  · rw [finishedRegs,advancedRegs,countRegister]
  · simpa only [advancedMemory] using finishedFrame

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_insert_exec
