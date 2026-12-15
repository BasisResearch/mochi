import MochiMread.TextLocalStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

def textPackedWordsData (data : MachineData) : MachineData :=
  {data with
    regs := {data.regs with
      rdx := UInt64.ofBitVec (data.regs.rdi.toBitVec &&& 137438953471#64)
      r9 := UInt64.ofBitVec ((((data.regs.rdi.toBitVec >>> 37).take 32) &&& 33554431#32).setWidth 64)}}

def textPackedData (data : MachineData) : MachineData :=
  textLocalStoreData (textPackedWordsData data)

theorem text_packed_words_registers (data : MachineData) :
    (textPackedWordsData data).regs={data.regs with
      rdx := UInt64.ofBitVec (data.regs.rdi.toBitVec &&& 137438953471#64)
      r9 := UInt64.ofBitVec ((((data.regs.rdi.toBitVec >>> 37).take 32) &&& 33554431#32).setWidth 64)} := rfl

theorem text_packed_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textPackedData data).dmem.get? address=data.dmem.get? address :=
  text_local_store_frame owned (textPackedWordsData data) separate

/-- All nine original packed-span instructions establish both local words and the actual encoding branch. -/
theorem text_packed_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some oldLength)
    (outside : ∀ offset : Nat, offset∈[17,27,30,34,37,44,48,53,56] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=(textPackedData data).dmem →
      current.zmms=data.zmms → current.regs=(textPackedWordsData data).regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.msb then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+9) ⟨data,base+17⟩ := by
  refine text_packed_values_exec data base stop (fuel+4) post code
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
  intro values memory vectors registers
  have valuesCode : BytesAt values.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have valuesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠values.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index := by
    rw [registers]
    exact separate
  have offsetAfter : Mem.loadInt values.dmem values.regs.rsp.toBitVec 8=some oldOffset := by
    rw [registers,memory]
    exact offsetWritable
  have lengthAfter : Mem.loadInt values.dmem (values.regs.rsp+8).toBitVec 8=some oldLength := by
    rw [registers,memory]
    exact lengthWritable
  refine text_local_stores_exec owned values base stop oldOffset oldLength (fuel+2) post valuesCode
    codeOwned valuesSeparate offsetAfter lengthAfter
    ⟨by simpa only [show Int64.ofNat 44=(44 : Int64) by rfl] using outside 44 (by decide),
     by simpa only [show Int64.ofNat 48=(48 : Int64) by rfl] using outside 48 (by decide)⟩ ?_
  intro stored storedMemory storedVectors storedRegisters
  have storedCode : BytesAt stored.dmem base.toBitVec readerPutTextBytes := by
    rw [storedMemory]
    exact bytesAt_frame (text_local_store_frame owned values valuesSeparate) codeOwned valuesCode
  have packedMemory : stored.dmem=(textPackedData data).dmem := by
    rw [storedMemory,textLocalStoreData,registers,memory]
    rfl
  have packedVectors : stored.zmms=data.zmms := storedVectors.trans vectors
  have packedRegisters : stored.regs=(textPackedWordsData data).regs := storedRegisters.trans registers
  have argument : stored.regs.rdi=data.regs.rdi := by
    rw [packedRegisters,text_packed_words_registers]
  refine text_latin_branch_exec stored base stop fuel post storedCode
    ⟨by simpa only [show Int64.ofNat 53=(53 : Int64) by rfl] using outside 53 (by decide),
     by simpa only [show Int64.ofNat 56=(56 : Int64) by rfl] using outside 56 (by decide)⟩ ?_
  intro final finalMemory finalVectors finalRegisters
  have result := resume final (finalMemory.trans packedMemory) (finalVectors.trans packedVectors)
    (finalRegisters.trans packedRegisters)
  simpa only [argument] using result

end Mochi.Machine.Mread
