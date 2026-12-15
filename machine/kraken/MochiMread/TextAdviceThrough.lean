import MochiMread.TextAdviceBeginWorld
import MochiMread.TextAdviceLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real advice entry, empty-table branch and complete finite descriptor loop reach the counter store. -/
theorem text_latin_advice_through_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count) (zero : data.regs.r8=0)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+175 ∧
        TextAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨data,base+122⟩,⟨world,none⟩⟩ := by
  have entered := text_latin_advice_begin_world data base world count code maps zero
  apply eventually_trans textMachine _ _ _ entered
  rintro ⟨⟨ready,pc⟩,output⟩ ⟨position,loop,sameWorld⟩
  change output=⟨world,none⟩ at sameWorld
  subst output
  by_cases empty : count=0
  · have atStore : pc=base+175 := by simpa only [empty,↓reduceIte] using position
    subst pc
    refine Eventually.done _ ⟨rfl,?_,rfl⟩
    simpa only [empty] using loop
  · have atAlign : pc=base+144 := by simpa only [empty,↓reduceIte] using position
    subst pc
    exact text_latin_advice_loop_world data ready base world count 0 code maps (by omega) loop admission

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_through_world
