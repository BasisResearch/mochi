import MochiMread.TextLatinExtendedResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

/-- The original ten-instruction extended-byte path preserves its source while committing both encoded bytes and the full count. -/
theorem text_latin_extended_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (byte : UInt8) (oldFirst oldSecond oldCount : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[280,283,286,290,294,298,305,308,311,315] →
      base+Int64.ofNat offset≠stop)
    (room : length.toNat≤65534)
    (character : data.regs.rax=byte.toUInt64)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (resume : ∀ current : MachineData,
      current.dmem=textLatinExtendedMemory data.dmem base length byte → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((byte.toBitVec.setWidth 32 &&& 63#32) ||| BitVec.ofInt 32 (-128)).setWidth 64)
        rdx := length+2} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+10) ⟨data,base+280⟩ := by
  let leadingByte := (0xC0 : UInt8) ||| (byte >>> 6)
  let leadingMemory := Mem.storeInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1 leadingByte.toBitVec.toInt
  let countMemory := Mem.storeInt leadingMemory (base+2118208).toBitVec 8 (length+2).toBitVec.toInt
  have leadingFrame : ∀ address, owned address → leadingMemory.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index inside
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using firstSeparate address member
  have leadingCode : BytesAt leadingMemory base.toBitVec readerPutTextBytes :=
    bytesAt_frame leadingFrame codeOwned code
  have countFrame : ∀ address, owned address → countMemory.get? address=leadingMemory.get? address := by
    intro address member
    exact Mem.get?_storeInt_of_ne _ _ _ 8 _ (countSeparate address member)
  have countCode : BytesAt countMemory base.toBitVec readerPutTextBytes :=
    bytesAt_frame countFrame codeOwned leadingCode
  have finalCode : BytesAt (textLatinExtendedMemory data.dmem base length byte)
      base.toBitVec readerPutTextBytes :=
    bytesAt_frame (text_latin_extended_memory_frame data.dmem base length byte owned
      firstSeparate secondSeparate countSeparate) codeOwned code
  have keptSource : Mem.loadInt leadingMemory data.regs.r8.toBitVec 1=some (byte.toNat : Int) := by
    have frame := loadInt_frame _ 1 leadingFrame (by
      intro index inside
      have zero : index=0 := by omega
      subst index
      simpa only [BitVec.add_zero] using sourceOwned)
    rw [frame]
    exact readable
  have keptCount : Mem.loadInt leadingMemory (base+2118208).toBitVec 8=some oldCount :=
    text_latin_count_after_leading data.dmem base length leadingByte oldCount (by omega) countSlot
  have keptSecond : Mem.loadInt countMemory ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond :=
    text_latin_second_byte_after_stores data.dmem base length leadingByte
      (length+2).toBitVec.toInt oldSecond room secondSlot
  refine text_latin_leading_exec data base stop byte (fuel+8) post code
    ⟨by simpa only [show Int64.ofNat 280=(280 : Int64) by rfl] using outside 280 (by decide),
     by simpa only [show Int64.ofNat 283=(283 : Int64) by rfl] using outside 283 (by decide)⟩ character ?_
  intro prepared preparedMemory preparedVectors preparedRegisters
  have preparedCode : BytesAt prepared.dmem base.toBitVec readerPutTextBytes := by
    rw [preparedMemory]
    exact code
  have firstAddress : (prepared.regs.r10+prepared.regs.rdx).toBitVec=
      (base+2118240).toBitVec+length.toBitVec := by
    rw [preparedRegisters,bufferRegister,indexRegister]
    rfl
  have preparedSlot : Mem.loadInt prepared.dmem (prepared.regs.r10+prepared.regs.rdx).toBitVec 1=some oldFirst := by
    rw [preparedMemory,firstAddress]
    exact firstSlot
  refine text_latin_leading_store_exec prepared base stop oldFirst (fuel+7) post preparedCode
    (by simpa only [show Int64.ofNat 286=(286 : Int64) by rfl] using outside 286 (by decide)) preparedSlot ?_
  intro stored storedMemory storedVectors storedRegisters
  have leadingBits : prepared.regs.rax.toBitVec.take 8=leadingByte.toBitVec := by
    rw [preparedRegisters]
    exact (text_latin_low_byte_of_word _).trans (text_latin_leading_word byte)
  have storedMemoryEq : stored.dmem=leadingMemory := by
    change stored.dmem=Mem.storeInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1 leadingByte.toBitVec.toInt
    rw [storedMemory,preparedMemory,firstAddress,leadingBits]
  have storedCode : BytesAt stored.dmem base.toBitVec readerPutTextBytes := by
    rw [storedMemoryEq]
    exact leadingCode
  have storedSource : Mem.loadInt stored.dmem stored.regs.r8.toBitVec 1=some (byte.toNat : Int) := by
    rw [storedMemoryEq,storedRegisters,preparedRegisters]
    exact keptSource
  refine text_latin_reload_exec stored base stop byte (fuel+6) post storedCode
    (by simpa only [show Int64.ofNat 290=(290 : Int64) by rfl] using outside 290 (by decide)) storedSource ?_
  intro loaded loadedMemory loadedVectors loadedRegisters
  have loadedMemoryEq : loaded.dmem=leadingMemory := loadedMemory.trans storedMemoryEq
  have loadedCode : BytesAt loaded.dmem base.toBitVec readerPutTextBytes := by
    rw [loadedMemoryEq]
    exact leadingCode
  refine text_latin_extended_advance_exec loaded base stop (fuel+5) post loadedCode
    (by simpa only [show Int64.ofNat 294=(294 : Int64) by rfl] using outside 294 (by decide)) ?_
  intro advanced advancedMemory advancedVectors advancedRegisters
  have advancedMemoryEq : advanced.dmem=leadingMemory := advancedMemory.trans loadedMemoryEq
  have advancedCode : BytesAt advanced.dmem base.toBitVec readerPutTextBytes := by
    rw [advancedMemoryEq]
    exact leadingCode
  have advancedCount : Mem.loadInt advanced.dmem (base+2118208).toBitVec 8=some oldCount := by
    rw [advancedMemoryEq]
    exact keptCount
  have advancedIndex : advanced.regs.rdx=length+2 := by
    rw [advancedRegisters,loadedRegisters,storedRegisters,preparedRegisters,indexRegister]
  refine text_latin_extended_count_exec advanced base stop oldCount (fuel+4) post advancedCode
    (by simpa only [show Int64.ofNat 298=(298 : Int64) by rfl] using outside 298 (by decide)) advancedCount ?_
  intro counted countedMemory countedVectors countedRegisters
  have countedMemoryEq : counted.dmem=countMemory := by
    rw [countedMemory,advancedMemoryEq,advancedIndex]
  have countedCode : BytesAt counted.dmem base.toBitVec readerPutTextBytes := by
    rw [countedMemoryEq]
    exact countCode
  have countedCharacter : counted.regs.rax=byte.toUInt64 := by
    rw [countedRegisters,advancedRegisters,loadedRegisters]
  refine text_latin_continuation_exec counted base stop byte (fuel+2) post countedCode
    ⟨by simpa only [show Int64.ofNat 305=(305 : Int64) by rfl] using outside 305 (by decide),
     by simpa only [show Int64.ofNat 308=(308 : Int64) by rfl] using outside 308 (by decide)⟩ countedCharacter ?_
  intro encoded encodedMemory encodedVectors encodedRegisters
  have encodedMemoryEq : encoded.dmem=countMemory := encodedMemory.trans countedMemoryEq
  have encodedCode : BytesAt encoded.dmem base.toBitVec readerPutTextBytes := by
    rw [encodedMemoryEq]
    exact countCode
  have secondAddress : (encoded.regs.r10+encoded.regs.rcx).toBitVec=
      (base+2118240).toBitVec+(length+1).toBitVec := by
    rw [encodedRegisters,countedRegisters,advancedRegisters,loadedRegisters,storedRegisters,
      preparedRegisters,bufferRegister,countRegister]
    rfl
  have encodedSlot : Mem.loadInt encoded.dmem (encoded.regs.r10+encoded.regs.rcx).toBitVec 1=some oldSecond := by
    rw [encodedMemoryEq,secondAddress]
    exact keptSecond
  refine text_latin_continuation_store_exec encoded base stop oldSecond (fuel+1) post encodedCode
    (by simpa only [show Int64.ofNat 311=(311 : Int64) by rfl] using outside 311 (by decide)) encodedSlot ?_
  intro written writtenMemory writtenVectors writtenRegisters
  have continuationBits : encoded.regs.rax.toBitVec.take 8=
      ((0x80 : UInt8) ||| (byte &&& 0x3F)).toBitVec := by
    rw [encodedRegisters]
    exact (text_latin_low_byte_of_word _).trans (text_latin_continuation_word byte)
  have writtenMemoryEq : written.dmem=textLatinExtendedMemory data.dmem base length byte := by
    rw [writtenMemory,encodedMemoryEq,secondAddress,continuationBits]
    rfl
  have writtenCode : BytesAt written.dmem base.toBitVec readerPutTextBytes := by
    rw [writtenMemoryEq]
    exact finalCode
  apply text_latin_extended_back_exec written base stop fuel post writtenCode
    (by simpa only [show Int64.ofNat 315=(315 : Int64) by rfl] using outside 315 (by decide))
  apply resume written writtenMemoryEq
  · exact writtenVectors.trans (encodedVectors.trans (countedVectors.trans (advancedVectors.trans
      (loadedVectors.trans (storedVectors.trans preparedVectors)))))
  · rw [writtenRegisters,encodedRegisters,countedRegisters,advancedRegisters,loadedRegisters,
      storedRegisters,preparedRegisters,indexRegister]

end Mochi.Machine.Mread
