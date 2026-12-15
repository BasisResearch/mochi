import MochiMread.TextLatinSlots

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_loop_tail_cut_distinct (data : MachineData) (base : Int64) :
    ∀ offset : Nat, offset∈[258,262,265] →
      base+Int64.ofNat offset≠
        base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) := by
  intro offset listed
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  cases bit : (data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64)
  · simp only [bit,Bool.false_eq_true,ite_false]
    exact relative_pc_ne base offset 216 (by omega) (by decide) (by omega)
  · simp only [bit,ite_true]
    exact relative_pc_ne base offset 267 (by omega) (by decide) (by omega)

theorem text_latin_loop_tail_world (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    Eventually textMachine
      (fun final => final.cpu.pc=
          base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
          final.cpu.data.regs={data.regs with r8 := data.regs.r8+1}) ∧ final.world=world)
      ⟨⟨data,base+258⟩,world⟩ := by
  let target := base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216)
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with r8 := data.regs.r8+1}
  apply text_cpu_block_world target post 3 ⟨data,base+258⟩ world live
  refine text_latin_loop_tail_exec data base target 0 post code
    ⟨text_latin_loop_tail_cut_distinct data base 258 (by decide),
     text_latin_loop_tail_cut_distinct data base 262 (by decide),
     text_latin_loop_tail_cut_distinct data base 265 (by decide)⟩ ?_
  intro current memory vectors registers
  exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩

theorem text_latin_loop_tail_safe (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=
          base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
          final.cpu.data.regs={data.regs with r8 := data.regs.r8+1}) ∧ final.world=world)
      steps ⟨⟨data,base+258⟩,world⟩ :=
  eventually_safe_prefixes (text_latin_loop_tail_world data base world live code)

theorem text_latin_loop_tail_witness (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=
        base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
      (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs={data.regs with r8 := data.regs.r8+1}) ∧ final.world=world :=
  text_eventually_witness _ _ (text_latin_loop_tail_world data base world live code)

end Mochi.Machine.Mread
