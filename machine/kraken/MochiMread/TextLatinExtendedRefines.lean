import MochiMread.TextLatinExtendedComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

theorem text_latin_extended_refines_old_step (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldFirst oldSecond oldCount : Int)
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
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
    (extended : ¬byte<0x80)
    (resume : ∀ current : MachineData,
      current.dmem=textLatinExtendedMemory data.dmem base length byte → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (((byte.toBitVec.setWidth 32 &&& 63#32) ||| BitVec.ofInt 32 (-128)).setWidth 64)
        rdx := length+2} →
      BytesAt current.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList →
      Mem.loadInt current.dmem (base+2118208).toBitVec 8=some ((pending.size+2 : Nat) : Int) →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+10) ⟨data,base+280⟩ := by
  refine text_latin_extended_exec owned data base stop length byte oldFirst oldSecond oldCount fuel post
    code codeOwned sourceOwned firstSeparate secondSeparate countSeparate outside room character
    indexRegister countRegister bufferRegister readable firstSlot secondSlot countSlot ?_
  intro current memory vectors registers
  apply resume current memory vectors registers
  · rw [memory]
    exact text_latin_extended_append_old_step data.dmem base length pending byte room size extended pendingAt
  · rw [memory,size]
    exact text_latin_extended_count_word data.dmem base length byte room
  · rw [memory]
    exact text_latin_extended_memory_frame data.dmem base length byte owned
      firstSeparate secondSeparate countSeparate

end Mochi.Machine.Mread
