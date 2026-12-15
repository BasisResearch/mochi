import MochiMread.TextLatinAsciiMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original five-instruction ASCII path loads the source, selects its encoding and commits the exact byte and physical count. -/
theorem text_latin_ascii_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (byte : UInt8) (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[239,243,245,247,254] → base+Int64.ofNat offset≠stop)
    (shortBuffer : length.toNat<65536)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (byteSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (ascii : byte<0x80)
    (resume : ∀ current : MachineData, current.dmem=textLatinAsciiMemory data.dmem base length byte →
      current.zmms=data.zmms → current.regs={data.regs with rax := byte.toUInt64} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base+239⟩ := by
  let countMemory := Mem.storeInt data.dmem (base+2118208).toBitVec 8 (length+1).toBitVec.toInt
  have countFrame : ∀ address, owned address → countMemory.get? address=data.dmem.get? address := by
    intro address member
    exact Mem.get?_storeInt_of_ne _ _ _ 8 _ (countSeparate address member)
  have countCode : BytesAt countMemory base.toBitVec readerPutTextBytes :=
    bytesAt_frame countFrame codeOwned code
  have byteAfter : Mem.loadInt countMemory ((base+2118240).toBitVec+length.toBitVec) 1=some oldByte := by
    have same : Mem.loadInt countMemory ((base+2118240).toBitVec+length.toBitVec) 1=
        Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1 := by
      apply Mem.loadInt_congr
      intro index inside
      have zero : index=0 := by omega
      subst index
      simp only [BitVec.add_zero]
      apply Mem.get?_storeInt_of_ne
      intro slot slotInside
      have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
      rw [bits]
      exact (text_latin_counter_disjoint base length.toNat slot shortBuffer slotInside).symm
    rw [same]
    exact byteSlot
  refine text_latin_byte_branch_exec data base stop byte (fuel+2) post code
    ⟨by simpa only [show Int64.ofNat 239=(239 : Int64) by rfl] using outside 239 (by decide),
     by simpa only [show Int64.ofNat 243=(243 : Int64) by rfl] using outside 243 (by decide),
     by simpa only [show Int64.ofNat 245=(245 : Int64) by rfl] using outside 245 (by decide)⟩ readable ?_
  intro selected memory vectors registers
  simp only [ascii,ite_true]
  have selectedCode : BytesAt selected.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have selectedCount : Mem.loadInt selected.dmem (base+2118208).toBitVec 8=some oldCount := by
    rw [memory]
    exact countSlot
  refine text_latin_ascii_count_exec selected base stop oldCount (fuel+1) post selectedCode
    (by simpa only [show Int64.ofNat 247=(247 : Int64) by rfl] using outside 247 (by decide)) selectedCount ?_
  intro counted countedMemory countedVectors countedRegisters
  have countedMemoryEq : counted.dmem=countMemory := by
    rw [countedMemory,memory,registers,countRegister]
  have countedCode : BytesAt counted.dmem base.toBitVec readerPutTextBytes := by
    rw [countedMemoryEq]
    exact countCode
  have target : (counted.regs.r10+counted.regs.rdx).toBitVec=
      (base+2118240).toBitVec+length.toBitVec := by
    rw [countedRegisters,registers,bufferRegister,indexRegister]
    rfl
  have countedByte : Mem.loadInt counted.dmem (counted.regs.r10+counted.regs.rdx).toBitVec 1=some oldByte := by
    rw [countedMemoryEq,target]
    exact byteAfter
  refine text_latin_ascii_byte_exec counted base stop oldByte fuel post countedCode
    (by simpa only [show Int64.ofNat 254=(254 : Int64) by rfl] using outside 254 (by decide)) countedByte ?_
  intro current currentMemory currentVectors currentRegisters
  apply resume current
  · rw [currentMemory,countedMemoryEq,target,countedRegisters,registers]
    have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by simp [BitVec.take,BitVec.extractLsb']
    rw [low]
    rfl
  · exact currentVectors.trans (countedVectors.trans vectors)
  · exact currentRegisters.trans (countedRegisters.trans registers)

end Mochi.Machine.Mread
