import MochiMread.StringCommit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- One nonfull insertion performs both exact stores and loads the next protected source byte. -/
theorem put_string_insert_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (byte nextByte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned (data.regs.r8+1).toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [48,51,55,59,63,67] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536)
    (countRegister : data.regs.rdx=length)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem (data.regs.r8+1).toBitVec 1=some (nextByte.toNat : Int))
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+432) length byte →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := length
          rdx := length+1
          r8 := data.regs.r8+1
          r9 := nextByte.toUInt64 } →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+74⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+48⟩ := by
  apply put_string_advance_exec execute executor data base stop (fuel+3) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro advanced advancedMemory advancedVectors advancedRegs
  have advancedCode : BytesAt advanced.dmem base.toBitVec putStringBytes := by
    rw [advancedMemory]
    exact code
  apply put_string_commit_exec execute executor owned advanced base stop length byte nextByte
    oldByte oldCount fuel post advancedCode codeOwned
    (by simpa only [advancedRegs] using sourceOwned) byteDisjoint countDisjoint (by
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
    (by simpa only [advancedMemory,advancedRegs] using nextSlot)
  intro finished finishedMemory finishedVectors finishedRegs finishedFrame
  apply resume
  · simpa only [advancedMemory] using finishedMemory
  · exact finishedVectors.trans advancedVectors
  · rw [finishedRegs,advancedRegs,countRegister]
  · simpa only [advancedMemory] using finishedFrame

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_insert_exec
