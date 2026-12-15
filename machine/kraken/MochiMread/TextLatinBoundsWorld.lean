import MochiMread.TextTouchedWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The complete original source guards reach cache accounting with their represented span intact. -/
theorem text_latin_good_bounds_world (data : MachineData) (base : Int64)
    (size offset : UInt64) (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+94 ∧
        (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
          final.cpu.data.regs={data.regs with rax := size-data.regs.r9,rbp := offset}) ∧
        final.world=world)
      ⟨⟨data,base+62⟩,world⟩ := by
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rax := size-data.regs.r9,rbp := offset}
  apply text_cpu_block_world (base+94) post 7 ⟨data,base+62⟩ world live
  apply text_latin_good_bounds_exec data base (base+94) size offset 0 post code
  · intro position listed
    have smaller : position<94 := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega
    exact relative_pc_ne base position 94 (by omega) (by decide) (by omega)
  · exact sizeWord
  · exact offsetWord
  · exact lengthBound
  · exact offsetBound
  · intro current memory vectors registers
    exact runsWith_stop (optionalCpuEngine textCpu) (base+94) post 0 ⟨current,base+94⟩ rfl
      ⟨memory,vectors,registers⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_good_bounds_world
