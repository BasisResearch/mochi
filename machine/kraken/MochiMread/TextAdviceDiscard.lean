import MochiMread.AdviceDiscard
import MochiMread.TextTouched

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual syscall continues after every admitted advisory reply, including all errors. -/
theorem text_latin_advice_syscall_world (data : MachineData) (base : Int64) (world : OutputWorld)
    (post : WorldState ProcessWorld → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (number : data.regs.rax=28) (advice : data.regs.rdx=4)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,base+160⟩ ∧ input.pending=world ∧ Admitted input)
    (next : ∀ (result : Return) (rcx r11 : UInt64) (flags : StatusFlags), result.Valid →
      Eventually textMachine post
        ⟨⟨finish data result rcx r11 flags,base+162⟩,⟨world,none⟩⟩) :
    Eventually textMachine post ⟨⟨data,base+160⟩,⟨world,none⟩⟩ := by
  apply step_cps
  apply text_advice_step
  refine advice_step_at data (base+160) ⟨world,none⟩ _ rfl
    (text_native_syscall_fetch_160 _ base code) number advice admission ?_
  intro input current pending mode outcome transition
  have actualNumber : input.state.data.regs.rax=28 := by simpa only [current] using number
  obtain ⟨result,rcx,r11,flags,valid,returned⟩ := advice_output_discard input outcome actualNumber transition
  rw [returned]
  simpa only [current,pending,completeKernel,enter,Int64.add_assoc,
    show (160+2 : Int64)=162 by rfl] using next result rcx r11 flags valid

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_syscall_world
