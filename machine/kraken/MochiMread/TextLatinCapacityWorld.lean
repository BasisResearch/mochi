import MochiMread.TextLatinPointer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_capacity_cut_distinct (base : Int64) (length : UInt64) :
    ∀ offset : Nat, offset∈[216,223,227,231,237] →
      base+Int64.ofNat offset≠base+(if length.toNat≤65534 then 239 else 320) := by
  intro offset listed
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  by_cases room : length.toNat≤65534
  · simp only [room,ite_true]
    exact relative_pc_ne base offset 239 (by omega) (by decide) (by omega)
  · simp only [room,ite_false]
    exact relative_pc_ne base offset 320 (by omega) (by decide) (by omega)

/-- The actual capacity prefix reaches either the byte body or the inline flush with its physical count-derived registers. -/
theorem text_latin_capacity_world (data : MachineData) (base : Int64) (length : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (bounded : length.toNat≤65536) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if length.toNat≤65534 then 239 else 320) ∧
        (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
          final.cpu.data.regs={data.regs with rdx := length,rax := length+2,rcx := length+1}) ∧
        final.world=world)
      ⟨⟨data,base+216⟩,world⟩ := by
  let target := base+(if length.toNat≤65534 then 239 else 320)
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rdx := length,rax := length+2,rcx := length+1}
  apply text_cpu_block_world target post 5 ⟨data,base+216⟩ world live
  refine text_latin_capacity_exec data base target length 0 post code
    ⟨text_latin_capacity_cut_distinct base length 216 (by decide),
     text_latin_capacity_cut_distinct base length 223 (by decide),
     text_latin_capacity_cut_distinct base length 227 (by decide),
     text_latin_capacity_cut_distinct base length 231 (by decide),
     text_latin_capacity_cut_distinct base length 237 (by decide)⟩ countWord bounded ?_
  intro current memory vectors registers
  exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩

theorem text_latin_capacity_safe (data : MachineData) (base : Int64) (length : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (bounded : length.toNat≤65536) :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=base+(if length.toNat≤65534 then 239 else 320) ∧
        (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
          final.cpu.data.regs={data.regs with rdx := length,rax := length+2,rcx := length+1}) ∧
        final.world=world)
      steps ⟨⟨data,base+216⟩,world⟩ :=
  eventually_safe_prefixes (text_latin_capacity_world data base length world live code countWord bounded)

theorem text_latin_capacity_witness (data : MachineData) (base : Int64) (length : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (bounded : length.toNat≤65536) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+(if length.toNat≤65534 then 239 else 320) ∧
      (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs={data.regs with rdx := length,rax := length+2,rcx := length+1}) ∧
      final.world=world :=
  text_eventually_witness _ _ (text_latin_capacity_world data base length world live code countWord bounded)

end Mochi.Machine.Mread
