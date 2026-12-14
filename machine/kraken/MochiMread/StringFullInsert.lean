import MochiMread.StringCommit
import MochiMread.StringReset

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The flushed path inserts into slot zero, records count one and reads the next source byte. -/
theorem put_string_flushed_insert_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (byte nextByte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned (data.regs.r8+1).toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+0#64)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [55,59,63,67] → base+.ofNat offset ≠ stop)
    (indexRegister : data.regs.rax=0)
    (countRegister : data.regs.rdx=1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+0#64) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem (data.regs.r8+1).toBitVec 1=some (nextByte.toNat : Int))
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+432) 0 byte →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := 0
          rdx := 1
          r8 := data.regs.r8+1
          r9 := nextByte.toUInt64 } →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+74⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+55⟩ := by
  apply put_string_source_advance_exec execute executor data base stop (fuel+3) post code
    (outside 55 (by decide))
  intro advanced advancedMemory advancedVectors advancedRegs
  have advancedCode : BytesAt advanced.dmem base.toBitVec putStringBytes := by
    rw [advancedMemory]
    exact code
  apply put_string_commit_exec execute executor owned advanced base stop 0 byte nextByte
    oldByte oldCount fuel post advancedCode codeOwned
    (by simpa only [advancedRegs] using sourceOwned) byteDisjoint countDisjoint (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) (by decide)
    (by rw [advancedRegs,indexRegister])
    (by rw [advancedRegs,countRegister]; rfl)
    (by simpa only [advancedRegs] using bufferRegister)
    (by simpa only [advancedRegs] using character)
    (by simpa only [advancedMemory,show (0 : UInt64).toBitVec=0#64 by rfl] using byteSlot)
    (by simpa only [advancedMemory] using countSlot)
    (by simpa only [advancedMemory,advancedRegs] using nextSlot)
  intro finished finishedMemory finishedVectors finishedRegs finishedFrame
  apply resume
  · simpa only [advancedMemory] using finishedMemory
  · exact finishedVectors.trans advancedVectors
  · rw [finishedRegs,advancedRegs]
    rw [←indexRegister,←countRegister]
  · simpa only [advancedMemory] using finishedFrame

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_flushed_insert_exec
