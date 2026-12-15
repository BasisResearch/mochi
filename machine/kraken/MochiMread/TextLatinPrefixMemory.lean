import MochiMread.TextLatinRebase

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem TextLatinPrefixResult.memory {data : MachineData} {base : Int64}
    {offset pointer counter : UInt64} {world : OutputWorld} {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final) :
    final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8
      (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0) :=
  result.frame.memory

theorem TextLatinPrefixResult.streamResources {owned : BitVec 64 → Prop} {data : MachineData}
    {base : Int64} {offset pointer counter origin : UInt64} {world : OutputWorld}
    {bytes : ByteArray} {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (resources : TextLatinStreamResources owned data base origin bytes)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot) :
    TextLatinStreamResources owned final.cpu.data base origin bytes := by
  refine ⟨bytesAt_frame (result.memoryFrame separate) resources.codeOwned resources.code,
    resources.codeOwned,?_,resources.sourceOwned,resources.sourceBound,
    resources.bufferSeparate,resources.countSeparate,resources.admission⟩
  apply bytesAt_frame (result.memoryFrame separate) ?_ resources.source
  intro index inside
  exact resources.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)

theorem TextLatinPrefixResult.countWord {data : MachineData} {base : Int64}
    {offset pointer counter : UInt64} {world : OutputWorld} {pending : ByteArray}
    {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (word : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (pending.size : Int)) :
    Mem.loadInt final.cpu.data.dmem (base+2118208).toBitVec 8=some (pending.size : Int) := by
  rw [result.memory]
  have kept := load_store_offsets_disjoint data.dmem base.toBitVec 2117984 2118208 8 8
    (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0)
    (by decide) (by decide) (by decide)
  have same : Mem.loadInt (Mem.storeInt data.dmem (base+2117984).toBitVec 8
      (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0))
      (base+2118208).toBitVec 8=Mem.loadInt data.dmem (base+2118208).toBitVec 8 := by
    simpa only [Int64.toBitVec_add,
      show (2117984 : Int64).toBitVec=BitVec.ofNat 64 2117984 by rfl,
      show (2118208 : Int64).toBitVec=BitVec.ofNat 64 2118208 by rfl] using kept
  exact same.trans word

theorem TextLatinPrefixResult.pendingAt {data : MachineData} {base : Int64}
    {offset pointer counter : UInt64} {world : OutputWorld} {pending : ByteArray}
    {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (bound : pending.size≤65536)
    (readable : BytesAt data.dmem (base+2118240).toBitVec pending.toList) :
    BytesAt final.cpu.data.dmem (base+2118240).toBitVec pending.toList := by
  intro index inside
  have indexBound : index<65536 := by
    have before : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
    omega
  rw [result.memory]
  apply Eq.trans (Mem.get?_storeInt_of_ne _ _ _ 8 _ ?_) (readable index inside)
  intro slot slotBound
  have separate := offset_address_ne base.toBitVec (2118240+index) (2117984+slot)
    (by omega) (by omega) (by omega)
  simpa only [Int64.toBitVec_add,
    show (2118240 : Int64).toBitVec=BitVec.ofNat 64 2118240 by rfl,
    show (2117984 : Int64).toBitVec=BitVec.ofNat 64 2117984 by rfl,
    BitVec.ofNat_add,BitVec.add_assoc] using separate

theorem TextLatinPrefixResult.slots {data : MachineData} {base : Int64}
    {offset pointer counter : UInt64} {world : OutputWorld} {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (slots : TextLatinSlots data.dmem base) : TextLatinSlots final.cpu.data.dmem base := by
  rw [result.memory]
  exact text_latin_slots_store _ _ _ _ _ slots

theorem TextLatinPrefixResult.savedWord {owned : BitVec 64 → Prop} {data : MachineData}
    {base : Int64} {offset pointer counter : UInt64} {world : OutputWorld}
    {final : WorldState ProcessWorld}
    (result : TextLatinPrefixResult data base offset pointer counter world final)
    (separate : ∀ address, owned address → ∀ slot, slot<8 →
      address≠(base+2117984).toBitVec+BitVec.ofNat 64 slot)
    (position : Nat) (value : Int)
    (ownedWord : ∀ index, index<8 →
      owned ((data.regs.rsp+UInt64.ofNat position).toBitVec+BitVec.ofNat 64 index))
    (word : Mem.loadInt data.dmem (data.regs.rsp+UInt64.ofNat position).toBitVec 8=some value) :
    Mem.loadInt final.cpu.data.dmem (final.cpu.data.regs.rsp+UInt64.ofNat position).toBitVec 8=some value := by
  have stack : final.cpu.data.regs.rsp=data.regs.rsp := result.frame.stack
  rw [stack,loadInt_frame _ 8 (result.memoryFrame separate) ownedWord]
  exact word

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.memory
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.streamResources
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.countWord
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.pendingAt
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.slots
#print axioms Mochi.Machine.Mread.TextLatinPrefixResult.savedWord
