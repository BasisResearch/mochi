import MochiMread.TextPackedRawWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

theorem text_packed_raw_tail_distinct (base : Int64) :
    ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56,414,421,428,432,435,436,437] →
      base+Int64.ofNat offset≠base+Int64.ofInt (-1568) := by
  intro offset listed same
  have unequal : (Int64.ofNat offset).toBitVec≠(Int64.ofInt (-1568)).toBitVec := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply unequal
  apply (BitVec.add_left_inj base.toBitVec).mp
  simpa only [Int64.toBitVec_add,BitVec.add_comm] using congrArg Int64.toBitVec same

theorem text_packed_raw_prefix_derived_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T) (size payload : UInt64) (oldOffset oldLength : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (sizeOwned : ∀ index, index<8 → owned ((base+2113880).toBitVec+BitVec.ofNat 64 index))
    (pointerOwned : ∀ index, index<8 → owned ((base+2113872).toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some oldLength)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
 :
    Eventually textMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
        TextPackedRawReady data tables size payload final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  exact text_packed_raw_prefix_world owned data base initial tables size payload oldOffset oldLength
    code codeOwned sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate
    offsetWritable lengthWritable (text_packed_raw_tail_distinct base) packed raw

end Mochi.Machine.Mread
