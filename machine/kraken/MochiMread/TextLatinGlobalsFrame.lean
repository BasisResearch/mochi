import MochiMread.TextLatinOriginalCaller

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The unchanged physical globals needed after a span decoder has established its output words. -/
structure TextLatinGlobals (memory : DataMem) (base : Int64)
    (size pointer counter length : UInt64) (count : Nat) : Prop where
  sizeWord : Mem.loadInt memory (base+2113880).toBitVec 8=some (size.toNat : Int)
  pointerWord : Mem.loadInt memory (base+2113872).toBitVec 8=some (pointer.toNat : Int)
  counterWord : Mem.loadInt memory (base+2117984).toBitVec 8=some (counter.toNat : Int)
  maps : TextAdviceMaps (Mem.storeInt memory (base+2117984).toBitVec 8
    (length+counter).toBitVec.toInt) base count

theorem TextLatinGlobals.frame {owned : BitVec 64 → Prop} {before after : DataMem} {base : Int64}
    {size pointer counter length : UInt64} {count : Nat}
    (globals : TextLatinGlobals before base size pointer counter length count)
    (frame : ∀ address, owned address → after.get? address=before.get? address)
    (sizeOwned : ∀ index, index<8 → owned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2117984).toBitVec+BitVec.ofNat 64 index))
    (countOwned : ∀ index, index<8 → owned ((base+2117992).toBitVec+BitVec.ofNat 64 index))
    (tableOwned : ∀ entry, entry<count → ∀ index, index<8 →
      owned ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64+BitVec.ofNat 64 index))
    (descriptorOwned : ∀ entry, entry<count → ∀ descriptor : UInt64,
      Mem.loadInt (Mem.storeInt before (base+2117984).toBitVec 8 (length+counter).toBitVec.toInt)
        ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64) 8=some (descriptor.toNat : Int) →
      ∀ index, index<16 → owned (descriptor.toBitVec+BitVec.ofNat 64 index)) :
    TextLatinGlobals after base size pointer counter length count := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [loadInt_frame _ 8 frame sizeOwned]
    exact globals.sizeWord
  · rw [loadInt_frame _ 8 frame pointerOwned]
    exact globals.pointerWord
  · rw [loadInt_frame _ 8 frame counterOwned]
    exact globals.counterWord
  · exact text_advice_maps_memory_frame owned _ _ base count globals.maps
      (text_store_memory_frame owned before after (base+2117984).toBitVec 8
        (length+counter).toBitVec.toInt frame) countOwned tableOwned descriptorOwned

/-- The actual decoded stack word and length register combine with the unchanged globals in the old span precondition. -/
theorem TextLatinGlobals.toPrefix {data : MachineData} {base : Int64}
    {size offset pointer counter length : UInt64} {count : Nat}
    (globals : TextLatinGlobals data.dmem base size pointer counter length count)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthRegister : data.regs.r9=length) (lengthBound : length.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-length.toNat)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    TextLatinPrefixInputs data base size offset pointer counter count := by
  refine ⟨code,globals.sizeWord,offsetWord,globals.pointerWord,globals.counterWord,?_,?_,?_,admission⟩
  · simpa only [lengthRegister] using lengthBound
  · simpa only [lengthRegister] using offsetBound
  · simpa only [lengthRegister] using globals.maps

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinGlobals.frame
#print axioms Mochi.Machine.Mread.TextLatinGlobals.toPrefix
