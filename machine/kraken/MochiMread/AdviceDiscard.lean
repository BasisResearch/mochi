import MochiMread.AdviceStep

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Advice always returns with the current streams and the exact native syscall frame. -/
theorem advice_output_discard (input : Input OutputWorld) (outcome : LinuxOutcome)
    (number : input.state.data.regs.rax=28) (transition : AdviceOutput input outcome) :
    ∃ (result : Return) (rcx r11 : UInt64) (flags : StatusFlags), result.Valid ∧
      outcome=.returned ⟨finish input.state.data result rcx r11 flags,(enter input).next⟩ input.pending := by
  cases transition with
  | output outcome previous =>
    have previousNumber := wide_linux_output_number input outcome previous
    rw [number] at previousNumber
    rcases previousNumber with write | exit
    · exact False.elim ((by decide : (28 : UInt64)≠1) write)
    · exact False.elim ((by decide : (28 : UInt64)≠231) exit)
  | discardSuccess rcx r11 flags number advice =>
    exact ⟨.success 0,rcx,r11,flags,(by change (0 : Nat)<2^63; omega),rfl⟩
  | discardError errno rcx r11 flags number advice valid =>
    exact ⟨.error errno,rcx,r11,flags,valid,rfl⟩

/-- The actual syscall continues after every admitted advisory reply, including all errors. -/
theorem put_slice_advice_syscall_world (data : MachineData) (base : Int64) (world : OutputWorld)
    (post : WorldState ProcessWorld → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (number : data.regs.rax=28) (advice : data.regs.rdx=4)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,base+209⟩ ∧ input.pending=world ∧ Admitted input)
    (next : ∀ (result : Return) (rcx r11 : UInt64) (flags : StatusFlags), result.Valid →
      Eventually adviceMachine post
        ⟨⟨finish data result rcx r11 flags,base+211⟩,⟨world,none⟩⟩) :
    Eventually adviceMachine post ⟨⟨data,base+209⟩,⟨world,none⟩⟩ := by
  apply step_cps
  refine advice_step_at data (base+209) ⟨world,none⟩ _ rfl
    (put_slice_advice_syscall_fetch_209 _ base code) number advice admission ?_
  intro input current pending mode outcome transition
  have actualNumber : input.state.data.regs.rax=28 := by simpa only [current] using number
  obtain ⟨result,rcx,r11,flags,valid,returned⟩ := advice_output_discard input outcome actualNumber transition
  rw [returned]
  simpa only [current,pending,completeKernel,enter,Int64.add_assoc,
    show (209+2 : Int64)=211 by rfl] using next result rcx r11 flags valid

end Mochi.Machine.Mread
