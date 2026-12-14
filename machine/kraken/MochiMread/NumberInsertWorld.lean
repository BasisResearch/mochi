import MochiMread.NumberOutputIteration
import MochiMread.NumberFullInsert

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine numberCpu numberMachine

/-- The exact pending-memory image and retained native state after one numeric insertion. -/
def NumberInserted (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (byte : UInt8) (current : MachineState) : Prop :=
  current.data.dmem=putCharMemory data.dmem (base+272) length byte ∧
  current.data.zmms=data.zmms ∧
  current.data.regs=
    { data.regs with
      rax := length
      rdx := length+1
      r8 := data.regs.r8-1 } ∧
  ∀ address, owned address → current.data.dmem.get? address=data.dmem.get? address

/-- A nonfull insertion reaches the source-pointer test with the unchanged live output world. -/
theorem put_number_insert_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (byte : UInt8) (oldByte oldCount : Int) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index)
    (shortBuffer : length.toNat < 65536) (countRegister : data.regs.rdx=length)
    (bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121488).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some oldCount) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+190 ∧ NumberInserted owned data base length byte final.cpu ∧
        final.world=world) ⟨⟨data,base+168⟩,world⟩ := by
  apply number_cpu_block_world (base+190) (NumberInserted owned data base length byte) 5 _ world live
  apply put_number_insert_exec (optionalCpuEngine numberCpu) number_scalar_executor owned data base (base+190)
    length byte oldByte oldCount 0 _ code codeOwned byteDisjoint countDisjoint (by
      intro offset member
      have small : offset < 190 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 190 (by omega) (by decide) (by omega))
    shortBuffer countRegister bufferRegister character byteSlot countSlot
  intro current memory vectors registers kept
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers,kept⟩

/-- The flushed-buffer insertion reaches the same source-pointer test with exact slot-zero contents. -/
theorem put_number_flushed_insert_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (byte : UInt8) (oldByte oldCount : Int) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121488).toBitVec+0#64)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121456).toBitVec+BitVec.ofNat 64 index)
    (indexRegister : data.regs.rax=0) (countRegister : data.regs.rdx=1)
    (bufferRegister : data.regs.rbx=UInt64.ofBitVec (base+2121488).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121488).toBitVec+0#64) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some oldCount) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+190 ∧ NumberInserted owned data base 0 byte final.cpu ∧
        final.world=world) ⟨⟨data,base+175⟩,world⟩ := by
  apply number_cpu_block_world (base+190) (NumberInserted owned data base 0 byte) 3 _ world live
  apply put_number_flushed_insert_exec (optionalCpuEngine numberCpu) number_scalar_executor owned data base (base+190)
    byte oldByte oldCount 0 _ code codeOwned byteDisjoint countDisjoint (by
      intro offset member
      have small : offset < 190 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 190 (by omega) (by decide) (by omega))
    indexRegister countRegister bufferRegister character byteSlot countSlot
  intro current memory vectors registers kept
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers,kept⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_insert_world
#print axioms Mochi.Machine.Mread.put_number_flushed_insert_world
