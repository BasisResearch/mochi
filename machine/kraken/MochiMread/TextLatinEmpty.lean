import MochiMread.TextLatinPrefix
import MochiMread.TextLatinComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem text_latin_empty_decoder : Mochi.Disk.R2.Read.latin1 ByteArray.empty=ByteArray.empty := rfl

/-- The actual empty-source epilogue restores the caller and preserves the unchanged empty decoder output. -/
theorem text_latin_empty_world (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (initial : OutputWorld) (pending : ByteArray) (savedRbx savedRbp : UInt64)
    (code : BytesAt caller.dmem base.toBitVec readerPutTextBytes)
    (source : caller.regs.r8=origin) (ending : caller.regs.r9=origin)
    (buffer : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec) (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop) :
    Eventually textMachine
      (TextLatinCompleteResult owned caller base stop origin ByteArray.empty initial pending savedRbx savedRbp)
      ⟨⟨caller,base+267⟩,⟨initial,none⟩⟩ := by
  have cursor : TextLatinCursor owned caller base origin ByteArray.empty ByteArray.empty.size pending
      ⟨⟨caller,base+267⟩,⟨initial,none⟩⟩ :=
    ⟨StringFrame.refl owned caller,by simpa using source,
      by simpa using ending,
      buffer,descriptor,pendingAt,countWord,slots,bound,rfl⟩
  have returned := text_latin_return_cursor_world owned caller caller base stop origin ByteArray.empty pending
    ⟨initial,none⟩ savedRbx savedRbp cursor code stackOwned rbxWord rbpWord returnWord outside
  apply eventually_weaken textMachine _ _ _ ?_ returned
  rintro final ⟨position,finalCursor,sameWorld⟩
  apply Or.inl
  refine ⟨position,?_,⟨pending,finalCursor,?_⟩⟩
  · rw [sameWorld]
  · simp only [sameWorld,text_latin_empty_decoder,ByteArray.toList_empty,List.append_nil]

theorem text_latin_empty_safe (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (initial : OutputWorld) (pending : ByteArray) (savedRbx savedRbp : UInt64)
    (code : BytesAt caller.dmem base.toBitVec readerPutTextBytes)
    (source : caller.regs.r8=origin) (ending : caller.regs.r9=origin)
    (buffer : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec) (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop) :
    ∀ steps, safePrefix textMachine (TextLatinCompleteResult owned caller base stop origin ByteArray.empty initial pending savedRbx savedRbp)
      steps ⟨⟨caller,base+267⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_empty_world owned caller base stop origin initial pending savedRbx savedRbp
    code source ending buffer descriptor pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)

theorem text_latin_empty_witness (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (origin : UInt64) (initial : OutputWorld) (pending : ByteArray) (savedRbx savedRbp : UInt64)
    (code : BytesAt caller.dmem base.toBitVec readerPutTextBytes)
    (source : caller.regs.r8=origin) (ending : caller.regs.r9=origin)
    (buffer : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec) (descriptor : caller.regs.rdi=1)
    (pendingAt : BytesAt caller.dmem (base+2118240).toBitVec pending.toList)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int))
    (slots : TextLatinSlots caller.dmem base) (bound : pending.size≤65536)
    (stackOwned : ∀ position : Nat, position∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ position : Nat, position∈[267,271,272,273] → base+Int64.ofNat position≠stop) :
    ∃ final : WorldState ProcessWorld, (TextLatinCompleteResult owned caller base stop origin ByteArray.empty initial pending savedRbx savedRbp) final :=
  text_eventually_witness _ _ (text_latin_empty_world owned caller base stop origin initial pending savedRbx savedRbp
    code source ending buffer descriptor pendingAt countWord slots bound stackOwned rbxWord rbpWord returnWord outside)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_empty_decoder
#print axioms Mochi.Machine.Mread.text_latin_empty_world

#print axioms Mochi.Machine.Mread.text_latin_empty_safe
#print axioms Mochi.Machine.Mread.text_latin_empty_witness
