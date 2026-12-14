import MochiMread.StringMachine
import MochiMread.StringFullInsert

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The exact pending-memory image and retained native state after one string insertion. -/
def StringInserted (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (byte nextByte : UInt8) (current : MachineState) : Prop :=
  current.data.dmem=putCharMemory data.dmem (base+432) length byte ∧
  current.data.zmms=data.zmms ∧
  current.data.regs=
    { data.regs with
      rax := length
      rdx := length+1
      r8 := data.regs.r8+1
      r9 := nextByte.toUInt64 } ∧
  ∀ address, owned address → current.data.dmem.get? address=data.dmem.get? address

/-- A nonfull insertion reaches the next-byte test with the unchanged live output world. -/
theorem put_string_insert_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (byte nextByte : UInt8) (oldByte oldCount : Int) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned (data.regs.r8+1).toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (shortBuffer : length.toNat < 65536) (countRegister : data.regs.rdx=length)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem (data.regs.r8+1).toBitVec 1=some (nextByte.toNat : Int)) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+74 ∧ StringInserted owned data base length byte nextByte final.cpu ∧
        final.world=world) ⟨⟨data,base+48⟩,world⟩ := by
  apply string_cpu_block_world (base+74) (StringInserted owned data base length byte nextByte) 6 _ world live
  apply put_string_insert_exec (optionalCpuEngine stringCpu) string_scalar_executor owned data base (base+74)
    length byte nextByte oldByte oldCount 0 _ code codeOwned sourceOwned byteDisjoint countDisjoint (by
      intro offset member
      have small : offset < 74 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 74 (by omega) (by decide) (by omega))
    shortBuffer countRegister bufferRegister character byteSlot countSlot nextSlot
  intro current memory vectors registers kept
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers,kept⟩

/-- The flushed-buffer insertion reaches the same next-byte test with exact slot-zero contents. -/
theorem put_string_flushed_insert_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (byte nextByte : UInt8) (oldByte oldCount : Int) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned (data.regs.r8+1).toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+0#64)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (indexRegister : data.regs.rax=0) (countRegister : data.regs.rdx=1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+0#64) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem (data.regs.r8+1).toBitVec 1=some (nextByte.toNat : Int)) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+74 ∧ StringInserted owned data base 0 byte nextByte final.cpu ∧
        final.world=world) ⟨⟨data,base+55⟩,world⟩ := by
  apply string_cpu_block_world (base+74) (StringInserted owned data base 0 byte nextByte) 4 _ world live
  apply put_string_flushed_insert_exec (optionalCpuEngine stringCpu) string_scalar_executor owned data base (base+74)
    byte nextByte oldByte oldCount 0 _ code codeOwned sourceOwned byteDisjoint countDisjoint (by
      intro offset member
      have small : offset < 74 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 74 (by omega) (by decide) (by omega))
    indexRegister countRegister bufferRegister character byteSlot countSlot nextSlot
  intro current memory vectors registers kept
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers,kept⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_insert_world
#print axioms Mochi.Machine.Mread.put_string_flushed_insert_world
