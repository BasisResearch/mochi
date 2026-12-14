import MochiMread.StringMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The shared store/load/store tail commits one character and retains protected source RAM. -/
theorem put_string_commit_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (byte nextByte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [59,63,67] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536)
    (indexRegister : data.regs.rax=length) (countRegister : data.regs.rdx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (nextByte.toNat : Int))
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+432) length byte →
      current.zmms=data.zmms → current.regs={data.regs with r9 := nextByte.toUInt64} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+74⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+59⟩ := by
  let target := (base+2121648).toBitVec+length.toBitVec
  let byteMemory := Mem.storeInt data.dmem target 1 byte.toBitVec.toInt
  have byteFrame : ∀ address, owned address → byteMemory.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index bounded
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using byteDisjoint address member
  have keptCount : Mem.loadInt byteMemory (base+2121616).toBitVec 8=some oldCount := by
    have unchanged : Mem.loadInt byteMemory (base+2121616).toBitVec 8=
        Mem.loadInt data.dmem (base+2121616).toBitVec 8 := by
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro byteIndex small
      have zero : byteIndex=0 := by omega
      subst byteIndex
      have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
      simpa only [BitVec.add_zero,target,bits] using
        put_string_counter_disjoint base length.toNat index shortBuffer bounded
    rw [unchanged]
    exact countSlot
  have keptNext : Mem.loadInt byteMemory data.regs.r8.toBitVec 1=some (nextByte.toNat : Int) := by
    have unchanged : Mem.loadInt byteMemory data.regs.r8.toBitVec 1=
        Mem.loadInt data.dmem data.regs.r8.toBitVec 1 := by
      apply Mem.loadInt_congr
      intro index bounded
      have zero : index=0 := by omega
      subst index
      simpa only [BitVec.add_zero] using byteFrame _ sourceOwned
    rw [unchanged]
    exact nextSlot
  have storedCode : BytesAt byteMemory base.toBitVec putStringBytes := bytesAt_frame byteFrame codeOwned code
  have address : (data.regs.r10+data.regs.rax).toBitVec=target := by
    rw [bufferRegister,indexRegister]
    rfl
  apply put_string_store_exec execute executor data base stop oldByte (fuel+2) post code
    (outside 59 (by decide)) (by simpa only [address] using byteSlot)
  intro stored storedMemory storedVectors storedRegs
  have storedMemoryEq : stored.dmem=byteMemory := by
    simpa only [address,character] using storedMemory
  have storedCodeEq : BytesAt stored.dmem base.toBitVec putStringBytes := by
    rw [storedMemoryEq]
    exact storedCode
  apply put_string_next_exec execute executor stored base stop nextByte (fuel+1) post storedCodeEq
    (outside 63 (by decide)) (by simpa only [storedMemoryEq,storedRegs] using keptNext)
  intro loaded loadedMemory loadedVectors loadedRegs
  have loadedMemoryEq : loaded.dmem=byteMemory := loadedMemory.trans storedMemoryEq
  have loadedCode : BytesAt loaded.dmem base.toBitVec putStringBytes := by
    rw [loadedMemoryEq]
    exact storedCode
  have count : loaded.regs.rdx=length+1 := by rw [loadedRegs,storedRegs,countRegister]
  apply put_string_count_exec execute executor loaded base stop oldCount fuel post loadedCode
    (outside 67 (by decide)) (by simpa only [loadedMemoryEq] using keptCount)
  intro finished finishedMemory finishedVectors finishedRegs
  have finalMemory : finished.dmem=putCharMemory data.dmem (base+432) length byte := by
    rw [finishedMemory,loadedMemoryEq,count,put_string_memory_eq]
  apply resume
  · exact finalMemory
  · exact finishedVectors.trans (loadedVectors.trans storedVectors)
  · rw [finishedRegs,loadedRegs,storedRegs]
  · rw [finalMemory]
    exact put_string_memory_frame data.dmem base length byte owned byteDisjoint countDisjoint

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_commit_exec
