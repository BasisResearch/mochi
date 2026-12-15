import MochiMread.TextLatinExtendedRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] runsWith

def TextLatinByteResult (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (current : MachineData) : Prop :=
  current.dmem=(if byte<0x80 then textLatinAsciiMemory data.dmem base length byte
    else textLatinExtendedMemory data.dmem base length byte) ∧
  current.zmms=data.zmms ∧
  (∃ nextRax nextRdx : UInt64, current.regs={data.regs with rax := nextRax,rdx := nextRdx}) ∧
  BytesAt current.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList ∧
  Mem.loadInt current.dmem (base+2118208).toBitVec 8=some ((textLatinStep pending byte).size : Int) ∧
  ∀ address, owned address → current.dmem.get? address=data.dmem.get? address

/-- Every byte follows the actual native encoding branch and implements one unchanged decoder step within 13 instructions. -/
theorem text_latin_byte_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (oldFirst oldSecond oldCount : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset∈[239,243,245,247,254,280,283,286,290,294,298,305,308,311,315] →
      base+Int64.ofNat offset≠stop)
    (room : length.toNat≤65534)
    (indexRegister : data.regs.rdx=length) (countRegister : data.regs.rcx=length+1)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countSlot : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some oldCount)
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList)
    (resume : ∀ current : MachineData, TextLatinByteResult owned data base length pending byte current →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+258⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+13) ⟨data,base+239⟩ := by
  by_cases ascii : byte<0x80
  · apply runsWith_fuel_mono (n := fuel+5) (by omega)
    refine text_latin_ascii_refines_old_step owned data base stop length pending byte oldFirst oldCount fuel post
      code codeOwned countSeparate
      (fun offset listed => outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide))
      (by omega) indexRegister countRegister bufferRegister readable firstSlot countSlot size pendingAt firstSeparate ascii ?_
    intro current memory vectors registers represented countWord frame
    apply resume current
    refine ⟨?_,vectors,⟨byte.toUInt64,data.regs.rdx,?_⟩,represented,?_,frame⟩
    · simpa only [ascii,ite_true] using memory
    · rw [registers]
    · simpa only [text_latin_step_size,ascii,ite_true] using countWord
  · refine text_latin_byte_branch_exec data base stop byte (fuel+10) post code
      ⟨by simpa only [show Int64.ofNat 239=(239 : Int64) by rfl] using outside 239 (by decide),
       by simpa only [show Int64.ofNat 243=(243 : Int64) by rfl] using outside 243 (by decide),
       by simpa only [show Int64.ofNat 245=(245 : Int64) by rfl] using outside 245 (by decide)⟩ readable ?_
    intro selected selectedMemory selectedVectors selectedRegisters
    simp only [ascii,ite_false]
    have selectedCode : BytesAt selected.dmem base.toBitVec readerPutTextBytes := by
      rw [selectedMemory]
      exact code
    have selectedSource : owned selected.regs.r8.toBitVec := by
      rw [selectedRegisters]
      exact sourceOwned
    have selectedReadable : Mem.loadInt selected.dmem selected.regs.r8.toBitVec 1=some (byte.toNat : Int) := by
      rw [selectedMemory,selectedRegisters]
      exact readable
    have selectedFirst : Mem.loadInt selected.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst := by
      rw [selectedMemory]
      exact firstSlot
    have selectedSecond : Mem.loadInt selected.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond := by
      rw [selectedMemory]
      exact secondSlot
    have selectedCount : Mem.loadInt selected.dmem (base+2118208).toBitVec 8=some oldCount := by
      rw [selectedMemory]
      exact countSlot
    have selectedPending : BytesAt selected.dmem (base+2118240).toBitVec pending.toList := by
      rw [selectedMemory]
      exact pendingAt
    refine text_latin_extended_refines_old_step owned selected base stop length pending byte oldFirst oldSecond
      oldCount fuel post selectedCode codeOwned selectedSource firstSeparate secondSeparate countSeparate
      (fun offset listed => outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) room
      (by rw [selectedRegisters]) (by rw [selectedRegisters]; exact indexRegister)
      (by rw [selectedRegisters]; exact countRegister) (by rw [selectedRegisters]; exact bufferRegister)
      selectedReadable selectedFirst selectedSecond selectedCount size selectedPending ascii ?_
    intro current memory vectors registers represented countWord frame
    apply resume current
    refine ⟨?_,vectors.trans selectedVectors,⟨current.regs.rax,length+2,?_⟩,represented,?_,?_⟩
    · simpa only [ascii,ite_false,selectedMemory] using memory
    · simp only [registers,selectedRegisters]
    · simpa only [text_latin_step_size,ascii,ite_false] using countWord
    · intro address member
      rw [frame address member,selectedMemory]

end Mochi.Machine.Mread
