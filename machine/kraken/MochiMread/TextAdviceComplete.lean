import MochiMread.TextAdviceThrough
import MochiMread.TextAdviceClearWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The physical continuation of tick's entire native cache-advice path. -/
structure TextAdviceComplete (data : MachineData) (base : Int64) (count : Nat)
    (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+186
  frame : TextAdviceLoop
    {data with dmem := Mem.storeInt data.dmem (base+2117984).toBitVec 8 0}
    base count final.cpu.data
  counter : Mem.loadInt final.cpu.data.dmem (base+2117984).toBitVec 8=some 0
  output : final.world=⟨world,none⟩

/-- Every actual advice entry terminates after visiting the represented descriptors and resetting the counter. -/
theorem text_latin_advice_complete_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count) (zero : data.regs.r8=0)
    (writable : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine (TextAdviceComplete data base count world)
      ⟨⟨data,base+122⟩,⟨world,none⟩⟩ := by
  have visited := text_latin_advice_through_world data base world count code maps zero admission
  apply eventually_trans textMachine _ _ _ visited
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,loop,sameWorld⟩
  change pc=base+175 at position
  subst pc
  change output=⟨world,none⟩ at sameWorld
  subst output
  have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
    rw [loop.frame.memory]
    exact code
  have currentWord : Mem.loadInt current.dmem (base+2117984).toBitVec 8=some old := by
    rw [loop.frame.memory]
    exact writable
  have cleared := text_latin_advice_clear_world current base world old currentCode currentWord
  apply eventually_weaken textMachine _ _ _ ?_ cleared
  intro final result
  obtain ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩ := result
  have exactMemory : final.cpu.data.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8 0 := by
    calc
      final.cpu.data.dmem=Mem.storeInt current.dmem (base+2117984).toBitVec 8 0 := memory
      _=Mem.storeInt data.dmem (base+2117984).toBitVec 8 0 :=
        congrArg (fun mem => Mem.storeInt mem (base+2117984).toBitVec 8 0) loop.frame.memory
  refine ⟨position,?_,?_,sameWorld⟩
  · constructor
    · refine ⟨exactMemory,vectors.trans loop.frame.vectors,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa only [registers] using loop.frame.stack
      · simpa only [registers] using loop.frame.rbp
      · simpa only [registers] using loop.frame.r9
      · simpa only [registers] using loop.frame.r12
      · simpa only [registers] using loop.frame.r13
      · simpa only [registers] using loop.frame.r14
      · simpa only [registers] using loop.frame.r15
    · simpa only [registers] using loop.table
    · simpa only [registers] using loop.advice
    · simpa only [registers] using loop.cursor
  · rw [exactMemory]
    exact text_advice_cleared_word data.dmem base

/-- Every finite prefix of the entire actual cache-advice path is safe. -/
theorem text_latin_advice_complete_safe (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count) (zero : data.regs.r8=0)
    (writable : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine (TextAdviceComplete data base count world)
      steps ⟨⟨data,base+122⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_advice_complete_world data base world count old code maps zero writable admission)

/-- The complete native cache-advice path has an inhabited physical result. -/
theorem text_latin_advice_complete_witness (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count) (zero : data.regs.r8=0)
    (writable : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some old)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, TextAdviceComplete data base count world final :=
  text_eventually_witness _ _
    (text_latin_advice_complete_world data base world count old code maps zero writable admission)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_complete_world
#print axioms Mochi.Machine.Mread.text_latin_advice_complete_safe
#print axioms Mochi.Machine.Mread.text_latin_advice_complete_witness
