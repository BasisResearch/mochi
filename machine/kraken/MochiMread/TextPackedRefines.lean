import MochiMread.TextPackedEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The original packed-cell native prefix establishes the unchanged Lean span action at its actual encoding branch. -/
theorem text_packed_entry_refines_old (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (tables : Mochi.Disk.R2.Read.T) (output : ByteArray)
    (oldOffset oldLength : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (offsetWritable : Mem.loadInt (textPrologueData data).dmem (textPrologueData data).regs.rsp.toBitVec 8=some oldOffset)
    (lengthWritable : Mem.loadInt (textPrologueData data).dmem ((textPrologueData data).regs.rsp+8).toBitVec 8=some oldLength)
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11,17,27,30,34,37,44,48,53,56] →
      base+Int64.ofNat offset≠stop)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (resume : ∀ current : MachineData,
      current.dmem=(textPackedData (textPrologueData data)).dmem → current.zmms=data.zmms →
      current.regs=(textPackedWordsData (textPrologueData data)).regs →
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
        (Except.ok (current.regs.rdx.toNat,current.regs.r9.toNat,data.regs.rdi.toBitVec.msb),output) →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.msb then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+14) ⟨data,base⟩ := by
  refine text_packed_entry_exec owned data base stop oldOffset oldLength fuel post code codeOwned
    savesSeparate slots localsSeparate offsetWritable lengthWritable outside packed ?_
  intro current memory vectors registers
  have argument : (textPrologueData data).regs.rdi=data.regs.rdi := by
    rw [text_prologue_registers]
  have selected := text_packed_words_refine_old tables (textPrologueData data) output (by
    simpa only [argument] using packed)
  have logical : (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (current.regs.rdx.toNat,current.regs.r9.toNat,data.regs.rdi.toBitVec.msb),output) := by
    rw [registers]
    simpa only [argument] using selected
  exact resume current memory vectors registers logical

end Mochi.Machine.Mread
