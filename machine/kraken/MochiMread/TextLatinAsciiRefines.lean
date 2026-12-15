import MochiMread.TextLatinAsciiComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_ascii_refines_old_step (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldByte oldCount : Int) (fuel : Nat) (post : MachineState → Prop)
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
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
    (byteSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (ascii : byte<0x80)
    (resume : ∀ current : MachineData, current.dmem=textLatinAsciiMemory data.dmem base length byte →
      current.zmms=data.zmms → current.regs={data.regs with rax := byte.toUInt64} →
      BytesAt current.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList →
      Mem.loadInt current.dmem (base+2118208).toBitVec 8=some ((pending.size+1 : Nat) : Int) →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base+239⟩ := by
  refine text_latin_ascii_exec owned data base stop length byte oldByte oldCount fuel post code
    codeOwned countSeparate outside shortBuffer indexRegister countRegister bufferRegister
    readable byteSlot countSlot ascii ?_
  intro current memory vectors registers
  apply resume current memory vectors registers
  · rw [memory]
    exact text_latin_ascii_append_old_step data.dmem base length pending byte shortBuffer size ascii pendingAt
  · rw [memory,size]
    exact text_latin_ascii_count_word data.dmem base length byte shortBuffer
  · rw [memory]
    exact text_latin_ascii_memory_frame data.dmem base length byte owned byteSeparate countSeparate

end Mochi.Machine.Mread
