import MochiMread.TextLatinCapacity

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

/-- With room for either encoding, the original capacity check, byte body and loop tail implement one decoder step. -/
theorem text_latin_iteration_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldFirst oldSecond : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset∈[216,223,227,231,237,239,243,245,247,254,280,283,286,290,294,298,305,308,311,315,258,262,265] →
      base+Int64.ofNat offset≠stop)
    (room : length.toNat≤65534)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
    (resume : ∀ current : MachineData,
      current.dmem=(if byte<0x80 then textLatinAsciiMemory data.dmem base length byte
        else textLatinExtendedMemory data.dmem base length byte) →
      current.zmms=data.zmms →
      (∃ nextRax nextRdx : UInt64, current.regs={data.regs with
        rax := nextRax,rdx := nextRdx,rcx := length+1,r8 := data.regs.r8+1}) →
      BytesAt current.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList →
      Mem.loadInt current.dmem (base+2118208).toBitVec 8=some ((textLatinStep pending byte).size : Int) →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+21) ⟨data,base+216⟩ := by
  refine text_latin_capacity_exec data base stop length (fuel+16) post code
    ⟨by simpa using outside 216 (by decide),by simpa using outside 223 (by decide),
     by simpa using outside 227 (by decide),by simpa using outside 231 (by decide),
     by simpa using outside 237 (by decide)⟩ countWord (by omega) ?_
  intro prepared preparedMemory preparedVectors preparedRegisters
  simp only [room,ite_true]
  have preparedCode : BytesAt prepared.dmem base.toBitVec readerPutTextBytes := by
    rw [preparedMemory]
    exact code
  refine text_latin_byte_exec owned prepared base stop length pending byte oldFirst oldSecond
    (length.toNat : Int) (fuel+3) post preparedCode codeOwned
    (by rw [preparedRegisters]; exact sourceOwned) firstSeparate secondSeparate countSeparate
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    room (by rw [preparedRegisters]) (by rw [preparedRegisters])
    (by rw [preparedRegisters]; exact bufferRegister)
    (by rw [preparedMemory,preparedRegisters]; exact readable)
    (by rw [preparedMemory]; exact firstSlot) (by rw [preparedMemory]; exact secondSlot)
    (by rw [preparedMemory]; exact countWord) size (by rw [preparedMemory]; exact pendingAt) ?_
  intro encoded result
  rcases result with ⟨encodedMemory,encodedVectors,⟨nextRax,nextRdx,encodedRegisters⟩,
    represented,encodedCount,frame⟩
  have encodedCode : BytesAt encoded.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame frame codeOwned preparedCode
  refine text_latin_loop_tail_exec encoded base stop fuel post encodedCode
    ⟨by simpa using outside 258 (by decide),by simpa using outside 262 (by decide),
     by simpa using outside 265 (by decide)⟩ ?_
  intro current currentMemory currentVectors currentRegisters
  have continued := resume current
    (by rw [currentMemory,encodedMemory,preparedMemory])
    (currentVectors.trans (encodedVectors.trans preparedVectors))
    ⟨nextRax,nextRdx,by simp only [currentRegisters,encodedRegisters,preparedRegisters]⟩
    (by rw [currentMemory]; exact represented) (by rw [currentMemory]; exact encodedCount)
    (by intro address member; rw [currentMemory,frame address member,preparedMemory])
  simpa only [encodedRegisters,preparedRegisters] using continued

end Mochi.Machine.Mread
