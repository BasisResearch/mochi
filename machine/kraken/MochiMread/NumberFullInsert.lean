import MochiMread.NumberCommit
import MochiMread.NumberOutputTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The flushed path inserts into slot zero, records count one and decrements the source pointer. -/
theorem put_number_flushed_insert_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (byte : UInt8)
    (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+0#64)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [175,179,183] → base+.ofNat offset ≠ stop)
    (indexRegister : data.regs.rax=0)
    (countRegister : data.regs.rdx=1)
    (bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121488).toBitVec+0#64) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some oldCount)
    (resume : ∀ current : MachineData,
      current.dmem=putCharMemory data.dmem (base+272) 0 byte →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := 0
          rdx := 1
          r8 := data.regs.r8-1 } →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+190⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+175⟩ := by
  apply put_number_source_advance_exec execute executor data base stop (fuel+2) post code
    (outside 175 (by decide))
  intro advanced advancedMemory advancedVectors advancedRegs
  have advancedCode : BytesAt advanced.dmem base.toBitVec putNumberBytes := by
    rw [advancedMemory]
    exact code
  apply put_number_commit_exec execute executor owned advanced base stop 0 byte
    oldByte oldCount fuel post advancedCode codeOwned
    byteDisjoint countDisjoint (by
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
  intro finished finishedMemory finishedVectors finishedRegs finishedFrame
  apply resume
  · simpa only [advancedMemory] using finishedMemory
  · exact finishedVectors.trans advancedVectors
  · rw [finishedRegs,advancedRegs]
    rw [←indexRegister,←countRegister]
  · simpa only [advancedMemory] using finishedFrame

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_flushed_insert_exec
