import MochiMread.TextLatinSetup

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_setup_cut_distinct (data : MachineData) (base : Int64) (pointer : UInt64) :
    ∀ position : Nat, position∈[186,193,200,205,208,211,214] →
      base+Int64.ofNat position≠base+(if (pointer+data.regs.rbp).toNat<
        (data.regs.r9+(pointer+data.regs.rbp)).toNat then 216 else 267) := by
  intro position listed
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
  split
  · exact relative_pc_ne base position 216 (by omega) (by decide) (by omega)
  · exact relative_pc_ne base position 267 (by omega) (by decide) (by omega)

def TextLatinSetupResult (data : MachineData) (base : Int64) (pointer : UInt64)
    (world : ProcessWorld) (final : WorldState ProcessWorld) : Prop :=
  final.cpu.pc=base+(if (pointer+data.regs.rbp).toNat<
    (data.regs.r9+(pointer+data.regs.rbp)).toNat then 216 else 267) ∧
  (final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
    final.cpu.data.regs={data.regs with
      r8 := pointer+data.regs.rbp
      r9 := data.regs.r9+(pointer+data.regs.rbp)
      r10 := UInt64.ofBitVec (base+2118240).toBitVec
      rdi := 1}) ∧ final.world=world

/-- Native source setup completes in the process model and retains the complete world and RAM. -/
theorem text_latin_setup_world (data : MachineData) (base : Int64) (pointer : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int)) :
    Eventually textMachine (TextLatinSetupResult data base pointer world) ⟨⟨data,base+186⟩,world⟩ := by
  let target := base+(if (pointer+data.regs.rbp).toNat<
    (data.regs.r9+(pointer+data.regs.rbp)).toNat then 216 else 267)
  let post := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
      state.data.regs={data.regs with
        r8 := pointer+data.regs.rbp
        r9 := data.regs.r9+(pointer+data.regs.rbp)
        r10 := UInt64.ofBitVec (base+2118240).toBitVec
        rdi := 1}
  apply text_cpu_block_world target post 7 ⟨data,base+186⟩ world live
  apply text_latin_setup_exec data base target pointer 0 post code
    (text_latin_setup_cut_distinct data base pointer) pointerWord
  intro current memory vectors registers
  exact runsWith_stop (optionalCpuEngine textCpu) target post 0 ⟨current,target⟩ rfl
    ⟨memory,vectors,registers⟩

theorem text_latin_setup_safe (data : MachineData) (base : Int64) (pointer : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int)) :
    ∀ steps, safePrefix textMachine (TextLatinSetupResult data base pointer world)
      steps ⟨⟨data,base+186⟩,world⟩ :=
  eventually_safe_prefixes (text_latin_setup_world data base pointer world live code pointerWord)

theorem text_latin_setup_witness (data : MachineData) (base : Int64) (pointer : UInt64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int)) :
    ∃ final : WorldState ProcessWorld, TextLatinSetupResult data base pointer world final :=
  text_eventually_witness _ _ (text_latin_setup_world data base pointer world live code pointerWord)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_setup_cut_distinct
#print axioms Mochi.Machine.Mread.text_latin_setup_world
#print axioms Mochi.Machine.Mread.text_latin_setup_safe
#print axioms Mochi.Machine.Mread.text_latin_setup_witness
