import MochiMread.TextLatinByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

theorem text_latin_byte_cut_distinct (base : Int64) :
    ∀ offset : Nat, offset∈[239,243,245,247,254,280,283,286,290,294,298,305,308,311,315] →
      base+Int64.ofNat offset≠base+258 := by
  intro offset listed same
  have unequal : (Int64.ofNat offset).toBitVec≠(258 : Int64).toBitVec := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply unequal
  apply (BitVec.add_left_inj base.toBitVec).mp
  simpa only [Int64.toBitVec_add,BitVec.add_comm] using congrArg Int64.toBitVec same

theorem text_latin_byte_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
 :
    Eventually textMachine
      (fun final => final.cpu.pc=base+258 ∧
        TextLatinByteResult owned data base length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base+239⟩,⟨initial,none⟩⟩ := by
  apply text_cpu_block_world (base+258)
    (fun cpu => TextLatinByteResult owned data base length pending byte cpu.data)
    13 ⟨data,base+239⟩ ⟨initial,none⟩ rfl
  refine text_latin_byte_exec owned data base (base+258) length pending byte oldFirst oldSecond oldCount 0
    (fun cpu => TextLatinByteResult owned data base length pending byte cpu.data)
    code codeOwned sourceOwned firstSeparate secondSeparate countSeparate (text_latin_byte_cut_distinct base)
    room indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot size pendingAt ?_
  intro current result
  simpa only [runsWith,ite_true] using result

theorem text_latin_byte_safe (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
 :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=base+258 ∧
        TextLatinByteResult owned data base length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩)
      steps ⟨⟨data,base+239⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_byte_world owned data base length pending byte initial oldFirst oldSecond oldCount
      code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room indexRegister countRegister
      bufferRegister readable firstSlot secondSlot countSlot size pendingAt)

theorem text_latin_byte_witness (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
 :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+258 ∧
      TextLatinByteResult owned data base length pending byte final.cpu.data ∧ final.world=⟨initial,none⟩ :=
  text_eventually_witness _ _ (text_latin_byte_world owned data base length pending byte initial oldFirst oldSecond oldCount
      code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room indexRegister countRegister
      bufferRegister readable firstSlot secondSlot countSlot size pendingAt)

end Mochi.Machine.Mread
