import MochiMread.NumberOutputStores
import MochiMread.NumberOutputMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The shared pair of stores commits one character and retains protected source RAM. -/
theorem put_number_commit_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (byte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [179,183] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536)
    (indexRegister : data.regs.rax=length) (countRegister : data.regs.rdx=length+1)
    (bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121488).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some oldCount)
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+272) length byte →
      current.zmms=data.zmms → current.regs=data.regs →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+190⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+179⟩ := by
  let target := (base+2121488).toBitVec+length.toBitVec
  let byteMemory := Mem.storeInt data.dmem target 1 byte.toBitVec.toInt
  have byteFrame : ∀ address, owned address → byteMemory.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index bounded
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using byteDisjoint address member
  have keptCount : Mem.loadInt byteMemory (base+2121456).toBitVec 8=some oldCount := by
    have unchanged : Mem.loadInt byteMemory (base+2121456).toBitVec 8=
        Mem.loadInt data.dmem (base+2121456).toBitVec 8 := by
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro byteIndex small
      have zero : byteIndex=0 := by omega
      subst byteIndex
      have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
      simpa only [BitVec.add_zero,target,bits] using
        put_number_counter_disjoint base length.toNat index shortBuffer bounded
    rw [unchanged]
    exact countSlot
  have storedCode : BytesAt byteMemory base.toBitVec putNumberBytes := bytesAt_frame byteFrame codeOwned code
  have address : (data.regs.rbx+data.regs.rax).toBitVec=target := by
    rw [bufferRegister,indexRegister]
    rfl
  apply put_number_store_exec execute executor data base stop oldByte (fuel+1) post code
    (outside 179 (by decide)) (by simpa only [address] using byteSlot)
  intro stored storedMemory storedVectors storedRegs
  have storedMemoryEq : stored.dmem=byteMemory := by
    simpa only [address,character] using storedMemory
  have storedCodeEq : BytesAt stored.dmem base.toBitVec putNumberBytes := by
    rw [storedMemoryEq]
    exact storedCode
  have count : stored.regs.rdx=length+1 := by rw [storedRegs,countRegister]
  apply put_number_count_exec execute executor stored base stop oldCount fuel post storedCodeEq
    (outside 183 (by decide)) (by simpa only [storedMemoryEq] using keptCount)
  intro finished finishedMemory finishedVectors finishedRegs
  have finalMemory : finished.dmem=putCharMemory data.dmem (base+272) length byte := by
    rw [finishedMemory,storedMemoryEq,count,put_number_memory_eq]
  apply resume
  · exact finalMemory
  · exact finishedVectors.trans storedVectors
  · rw [finishedRegs,storedRegs]
  · rw [finalMemory]
    exact put_number_memory_frame data.dmem base length byte owned byteDisjoint countDisjoint

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_commit_exec
