import MochiMread.TextRawResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure TextPackedRawEntryInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload : UInt64) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutTextBytes
  codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int)
  pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int)
  sizeOwned : ∀ index, index<8 → owned ((base+2113880).toBitVec+BitVec.ofNat 64 index)
  pointerOwned : ∀ index, index<8 → owned ((base+2113872).toBitVec+BitVec.ofNat 64 index)
  savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
    ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  slots : PutSliceStackWords data 2
  localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
    ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
      BitVec.ofNat 64 offset+BitVec.ofNat 64 index
  offsetWritable : ∃ old : Int,
    Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some old
  lengthWritable : ∃ old : Int,
    Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some old
  packed : data.regs.rdi.toBitVec.getLsbD 62=false
  raw : data.regs.rdi.toBitVec.msb=false

theorem TextPackedRawEntryInputs.prefixWorld {owned : BitVec 64 → Prop} {data : MachineData}
    {base : Int64} {size payload : UInt64}
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (tables : Mochi.Disk.R2.Read.T) (initial : OutputWorld) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
        TextPackedRawReady data tables size payload final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨oldOffset,offsetWritable⟩ := entry.offsetWritable
  obtain ⟨oldLength,lengthWritable⟩ := entry.lengthWritable
  exact text_packed_raw_prefix_derived_world owned data base initial tables size payload oldOffset oldLength
    entry.code entry.codeOwned entry.sizeWord entry.pointerWord entry.sizeOwned entry.pointerOwned
    entry.savesSeparate entry.slots entry.localsSeparate offsetWritable lengthWritable entry.packed entry.raw

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextPackedRawEntryInputs.prefixWorld
