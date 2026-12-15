import MochiMread.TextPackedRawRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

def TextPackedRawReady (data : MachineData) (tables : Mochi.Disk.R2.Read.T)
    (size payload : UInt64) (state : MachineState) : Prop :=
  state.data.dmem=(textPackedData (textPrologueData data)).dmem ∧
  state.data.zmms=data.zmms ∧
  state.data.regs={data.regs with
    rdi := payload
    rsi := size
    rdx := (textPackedWordsData data).regs.rdx
    rcx := (textPackedWordsData data).regs.r9
    r9 := (textPackedWordsData data).regs.r9} ∧
  Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
    Mochi.Disk.R2.Read.putSlice tables.obj state.data.regs.rdx.toNat state.data.regs.rcx.toNat

theorem text_packed_raw_prefix_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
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
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56,414,421,428,432,435,436,437] →
      base+Int64.ofNat offset≠(base+Int64.ofInt (-1568)))
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (raw : data.regs.rdi.toBitVec.msb=false)
 :
    Eventually textMachine
      (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
        TextPackedRawReady data tables size payload final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  apply text_cpu_block_world (base+Int64.ofInt (-1568))
    (TextPackedRawReady data tables size payload) 21 ⟨data,base⟩ ⟨initial,none⟩ rfl
  refine text_packed_raw_refines_old owned data base (base+Int64.ofInt (-1568)) tables size payload
    oldOffset oldLength 0 (TextPackedRawReady data tables size payload) code codeOwned
    sizeWord pointerWord sizeOwned pointerOwned savesSeparate slots localsSeparate offsetWritable
    lengthWritable outside packed raw ?_
  intro current memory vectors registers logical
  simpa only [runsWith,ite_true] using
    (show TextPackedRawReady data tables size payload ⟨current,base+Int64.ofInt (-1568)⟩ from
      ⟨memory,vectors,registers,logical⟩)

end Mochi.Machine.Mread
