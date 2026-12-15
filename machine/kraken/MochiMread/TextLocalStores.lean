import MochiMread.TextFlag

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

def textLocalStoreData (data : MachineData) : MachineData :=
  {data with
    dmem := Mem.storeInt
      (Mem.storeInt data.dmem data.regs.rsp.toBitVec 8 data.regs.rdx.toBitVec.toInt)
      (data.regs.rsp+8).toBitVec 8 data.regs.r9.toBitVec.toInt}

theorem text_local_slots_disjoint (sp : UInt64) (first last : Nat)
    (firstBound : first<8) (lastBound : last<8) :
    (sp+8).toBitVec+BitVec.ofNat 64 first≠sp.toBitVec+BitVec.ofNat 64 last := by
  have separate := stack_words_disjoint (sp.toBitVec+8#64) 0 8 first last
    (by decide) (by decide) firstBound lastBound (by decide)
  simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.sub_zero,
    show BitVec.ofNat 64 8=8#64 by rfl,BitVec.add_sub_cancel,UInt64.toBitVec_add,
    show (8 : UInt64).toBitVec=8#64 by rfl] using separate

theorem text_local_store_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textLocalStoreData data).dmem.get? address=data.dmem.get? address := by
  intro address member
  have first := Mem.get?_storeInt_of_ne data.dmem data.regs.rsp.toBitVec address 8
    data.regs.rdx.toBitVec.toInt (by
      intro index inside
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using
        separate address member 0 (by decide) index inside)
  have second := Mem.get?_storeInt_of_ne
    (Mem.storeInt data.dmem data.regs.rsp.toBitVec 8 data.regs.rdx.toBitVec.toInt)
    (data.regs.rsp+8).toBitVec address 8 data.regs.r9.toBitVec.toInt (by
      intro index inside
      exact separate address member 8 (by decide) index inside)
  exact second.trans first

/-- Both native local stores compose, retain each other and preserve all declared code bytes. -/
theorem text_local_stores_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some oldLength)
    (outside : base+44≠stop ∧ base+48≠stop)
    (resume : ∀ current : MachineData, current.dmem=(textLocalStoreData data).dmem →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+53⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+44⟩ := by
  refine text_packed_store_44_exec data base stop oldOffset (fuel+1) post code outside.1 offsetWritable ?_
  intro first memory vectors registers
  have firstFrame : ∀ address, owned address → first.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [memory]
    apply Mem.get?_storeInt_of_ne
    intro index inside
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using
      separate address member 0 (by decide) index inside
  have firstCode := bytesAt_frame firstFrame codeOwned code
  have localFrame : ∀ address, (∃ index, index<8 ∧ address=(data.regs.rsp+8).toBitVec+BitVec.ofNat 64 index) →
      first.dmem.get? address=data.dmem.get? address := by
    rintro address ⟨index,inside,rfl⟩
    rw [memory]
    apply Mem.get?_storeInt_of_ne
    intro other otherInside
    exact text_local_slots_disjoint data.regs.rsp index other inside otherInside
  have lengthAfter : Mem.loadInt first.dmem (first.regs.rsp+8).toBitVec 8=some oldLength := by
    rw [registers,loadInt_frame _ 8 localFrame (fun index inside => ⟨index,inside,rfl⟩)]
    exact lengthWritable
  refine text_packed_store_48_exec first base stop oldLength fuel post firstCode outside.2 lengthAfter ?_
  intro final finalMemory finalVectors finalRegisters
  apply resume final
  · rw [finalMemory,registers,memory]
    rfl
  · exact finalVectors.trans vectors
  · exact finalRegisters.trans registers

end Mochi.Machine.Mread
