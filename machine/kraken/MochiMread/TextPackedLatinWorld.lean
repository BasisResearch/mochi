import MochiMread.TextPackedRefines
import MochiMread.TextPackedReturnWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

structure TextPackedLatinReady (data : MachineData) (tables : Mochi.Disk.R2.Read.T)
    (state : MachineState) : Prop where
  memory : state.data.dmem=(textPackedData (textPrologueData data)).dmem
  vectors : state.data.zmms=data.zmms
  registers : state.data.regs=(textPackedWordsData (textPrologueData data)).regs
  logical : ∀ output : ByteArray,
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok (state.data.regs.rdx.toNat,state.data.regs.r9.toNat,true),output)

/-- The original packed Latin entry reaches its real bounds checks with the unchanged span action. -/
theorem text_packed_latin_prefix_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (initial : OutputWorld) (tables : Mochi.Disk.R2.Read.T)
    (oldOffset oldLength : Int)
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
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false)
    (latin : data.regs.rdi.toBitVec.msb=true) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+62 ∧ TextPackedLatinReady data tables final.cpu ∧
        final.world=⟨initial,none⟩)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  apply text_cpu_block_world (base+62) (TextPackedLatinReady data tables) 14
    ⟨data,base⟩ ⟨initial,none⟩ rfl
  refine text_packed_entry_exec owned data base (base+62) oldOffset oldLength 0
    (TextPackedLatinReady data tables) code codeOwned savesSeparate slots localsSeparate
    offsetWritable lengthWritable ?_ packed ?_
  · intro offset listed same
    have unequal : (Int64.ofNat offset).toBitVec≠(62 : Int64).toBitVec := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply unequal
    apply (BitVec.add_left_inj base.toBitVec).mp
    simpa only [Int64.toBitVec_add,BitVec.add_comm] using congrArg Int64.toBitVec same
  · intro current memory vectors registers
    simp only [latin,↓reduceIte]
    have ready : TextPackedLatinReady data tables ⟨current,base+62⟩ := by
      refine ⟨memory,vectors,registers,?_⟩
      intro output
      have argument : (textPrologueData data).regs.rdi=data.regs.rdi := by
        rw [text_prologue_registers]
      have logical := text_packed_words_refine_old tables (textPrologueData data) output
        (by simpa only [argument] using packed)
      simpa only [registers,argument,latin] using logical
    simpa only [runsWith,ite_true] using ready

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_latin_prefix_world
