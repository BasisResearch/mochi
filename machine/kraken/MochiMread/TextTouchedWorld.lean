import MochiMread.TextTouched
import MochiMread.TextAdviceEntry
import MochiMread.AdviceMemory
import MochiMmap.StoreWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual counter prefix and optional advice preserve live values and choose the exact final touched word. -/
structure TextTickComplete (data : MachineData) (base : Int64) (counter : UInt64)
    (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+186
  frame : TextAdviceFrame
    {data with
      dmem := Mem.storeInt data.dmem (base+2117984).toBitVec 8
        (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0)}
    final.cpu.data
  counter : Mem.loadInt final.cpu.data.dmem (base+2117984).toBitVec 8=
    some (if (data.regs.r9+counter).toNat≤262143 then ((data.regs.r9+counter).toNat : Int) else 0)
  output : final.world=⟨world,none⟩

/-- Both actual tick branches terminate, including the complete cache-advice loop when the bound is crossed. -/
theorem text_latin_tick_complete_world (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (counterWord : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some (counter.toNat : Int))
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine (TextTickComplete data base counter world)
      ⟨⟨data,base+94⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if (data.regs.r9+counter).toNat≤262143 then 186 else 119
  let post := fun state : MachineState =>
    state.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt ∧
      state.data.zmms=data.zmms ∧ state.data.regs={data.regs with rax := data.regs.r9+counter}
  have native : runsWith (optionalCpuEngine textCpu) (base+target) post 5 ⟨data,base+94⟩ := by
    apply text_latin_tick_dispatch_exec (optionalCpuEngine textCpu) text_scalar_executor
      data base (base+target) counter 0 post code
    · intro offset member
      have bounded : offset<119 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=186 ∨ target=119 := by dsimp [target]; split <;> simp
      rcases possible with skipped | active
      · rw [skipped]
        exact relative_pc_ne base offset 186 (by omega) (by decide) (by omega)
      · rw [active]
        exact relative_pc_ne base offset 119 (by omega) (by decide) (by omega)
    · exact counterWord
    · intro pointed memory vectors registers
      exact runsWith_stop (optionalCpuEngine textCpu) (base+target) post 0
        ⟨pointed,base+target⟩ rfl ⟨memory,vectors,registers⟩
  have entered := text_cpu_block_world (base+target) post 5 ⟨data,base+94⟩ ⟨world,none⟩ rfl native
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨pointed,pc⟩,output⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change output=⟨world,none⟩ at sameWorld
  subst output
  have currentWord : Mem.loadInt pointed.dmem (base+2117984).toBitVec 8=
      some ((data.regs.r9+counter).toNat : Int) := by
    rw [memory]
    exact load_stored_u64 data.dmem (base+2117984).toBitVec (data.regs.r9+counter).toBitVec
  by_cases small : (data.regs.r9+counter).toNat≤262143
  · have location : pc=base+186 := by simpa only [target,small,↓reduceIte] using position
    subst pc
    apply Eventually.done
    refine ⟨rfl,?_,?_,rfl⟩
    · refine ⟨?_,vectors,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa only [small,↓reduceIte] using memory
      all_goals rw [registers]
    · simpa only [small,↓reduceIte] using currentWord
  · have location : pc=base+119 := by simpa only [target,small,↓reduceIte] using position
    subst pc
    have currentCode : BytesAt pointed.dmem base.toBitVec readerPutTextBytes := by
      rw [memory]
      intro index bounded
      exact (Mem.get?_storeInt_of_ne data.dmem (base+2117984).toBitVec
        (base.toBitVec+BitVec.ofNat 64 index) 8 (data.regs.r9+counter).toBitVec.toInt
        (fun slot inside => text_latin_touched_code_disjoint base index slot
          (by simpa only [show readerPutTextBytes.length=447 by rfl] using bounded) inside)).trans
        (code index bounded)
    have currentMaps : TextAdviceMaps pointed.dmem base count := by rw [memory]; exact maps
    have advised := text_latin_advice_entry_world pointed base world count
      ((data.regs.r9+counter).toNat : Int) currentCode currentMaps currentWord admission
    apply eventually_weaken textMachine _ _ _ ?_ advised
    intro final completed
    have resetMemory : final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8 0 := by
      have after := completed.frame.frame.memory
      change final.cpu.data.dmem=Mem.storeInt pointed.dmem (base+2117984).toBitVec 8 0 at after
      rw [after,memory]
      exact Mem.storeBytes_storeBytes data.dmem (base+2117984).toBitVec
        (Int.toBytes 8 (data.regs.r9+counter).toBitVec.toInt) (Int.toBytes 8 0)
        (by simp only [Int.toBytes_length])
    refine ⟨completed.continuation,?_,?_,completed.output⟩
    · refine ⟨?_,completed.frame.frame.vectors.trans vectors,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa only [small,↓reduceIte] using resetMemory
      · calc
          final.cpu.data.regs.rsp=pointed.regs.rsp := completed.frame.frame.stack
          _=data.regs.rsp := by rw [registers]
      · calc
          final.cpu.data.regs.rbp=pointed.regs.rbp := completed.frame.frame.rbp
          _=data.regs.rbp := by rw [registers]
      · calc
          final.cpu.data.regs.r9=pointed.regs.r9 := completed.frame.frame.r9
          _=data.regs.r9 := by rw [registers]
      · calc
          final.cpu.data.regs.r12=pointed.regs.r12 := completed.frame.frame.r12
          _=data.regs.r12 := by rw [registers]
      · calc
          final.cpu.data.regs.r13=pointed.regs.r13 := completed.frame.frame.r13
          _=data.regs.r13 := by rw [registers]
      · calc
          final.cpu.data.regs.r14=pointed.regs.r14 := completed.frame.frame.r14
          _=data.regs.r14 := by rw [registers]
      · calc
          final.cpu.data.regs.r15=pointed.regs.r15 := completed.frame.frame.r15
          _=data.regs.r15 := by rw [registers]
    · simpa only [small,↓reduceIte] using completed.counter

/-- Every finite prefix of both native tick branches is safe. -/
theorem text_latin_tick_complete_safe (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (counterWord : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some (counter.toNat : Int))
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextTickComplete data base counter world)
      steps ⟨⟨data,base+94⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_tick_complete_world data base counter world count code counterWord maps admission)

/-- The whole native tick prefix and optional advice have an inhabited final result. -/
theorem text_latin_tick_complete_witness (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (counterWord : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some (counter.toNat : Int))
    (maps : TextAdviceMaps
      (Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, TextTickComplete data base counter world final :=
  text_eventually_witness _ _
    (text_latin_tick_complete_world data base counter world count code counterWord maps admission)

/-- Every completed native tick restores the physical counter invariant. -/
theorem text_latin_tick_counter_bounded (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : TextTickComplete data base counter world final) :
    ∃ next : UInt64, next.toNat≤262143 ∧
      Mem.loadInt final.cpu.data.dmem (base+2117984).toBitVec 8=some (next.toNat : Int) := by
  by_cases small : (data.regs.r9+counter).toNat≤262143
  · refine ⟨data.regs.r9+counter,small,?_⟩
    simpa only [small,↓reduceIte] using completed.counter
  · refine ⟨0,(by decide),?_⟩
    change Mem.loadInt final.cpu.data.dmem (base+2117984).toBitVec 8=some (0 : Int)
    exact completed.counter.trans (by rw [if_neg small])

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_tick_complete_world
#print axioms Mochi.Machine.Mread.text_latin_tick_complete_safe
#print axioms Mochi.Machine.Mread.text_latin_tick_complete_witness
#print axioms Mochi.Machine.Mread.text_latin_tick_counter_bounded
