import MochiMread.TextAdviceDiscard
import MochiMread.TextAdvicePrepare
import MochiMread.TextAdviceAdvanceWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- One actual descriptor visit includes its four loads, every advisory reply and the native loop back edge. -/
theorem text_latin_advice_one_world (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (maps : TextAdviceMaps data.dmem base count)
    (live : index<count) (loop : TextAdviceLoop data base index current)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if index+1<count then 144 else 175) ∧
        TextAdviceLoop data base (index+1) final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨current,base+144⟩,⟨world,none⟩⟩ := by
  have prepared := text_latin_advice_prepare_world data current base world count index code maps live loop
  apply eventually_trans textMachine _ _ _ prepared
  rintro ⟨⟨ready,pc⟩,output⟩ ⟨position,nextLoop,number,sameWorld⟩
  change pc=base+160 at position
  subst pc
  change output=⟨world,none⟩ at sameWorld
  subst output
  have currentCode : BytesAt ready.dmem base.toBitVec readerPutTextBytes := by
    rw [nextLoop.frame.memory]
    exact code
  apply text_latin_advice_syscall_world ready base world _ currentCode number nextLoop.advice
    (admission ready world)
  intro result rcx r11 flags valid
  have afterLoop : TextAdviceLoop data base index (finish ready result rcx r11 flags) :=
    ⟨TextAdviceFrame.finish data ready nextLoop.frame result rcx r11 flags,
     nextLoop.table,nextLoop.advice,nextLoop.cursor⟩
  exact text_latin_advice_advance_world data (finish ready result rcx r11 flags) base world
    count index code maps live afterLoop

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_one_world
