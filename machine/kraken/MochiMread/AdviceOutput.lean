import MochiMread.WidePutSliceLargeComplete

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Existing Linux output and the raw madvise(DONTNEED) interface.
Ordinary RAM byte stability after cache dropping is an explicit fidelity
assumption for immutable backing files. This relation allows either kernel
success or any valid errno and models the native register clobbers. -/
inductive AdviceOutput (input : Input OutputWorld) : LinuxOutcome → Prop where
  | output (outcome : LinuxOutcome) (transition : WideLinuxOutput input outcome) :
      AdviceOutput input outcome
  | discardSuccess (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=28) (advice : input.state.data.regs.rdx=4) :
      AdviceOutput input (.returned
        ⟨finish input.state.data (.success 0) rcx r11 flags,(enter input).next⟩ input.pending)
  | discardError (errno : Nat) (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=28) (advice : input.state.data.regs.rdx=4)
      (valid : 0<errno ∧ errno≤4095) :
      AdviceOutput input (.returned
        ⟨finish input.state.data (.error errno) rcx r11 flags,(enter input).next⟩ input.pending)

/-- Outside the new syscall number the extended relation equals the earlier wider output relation. -/
theorem advice_output_iff_wide (input : Input OutputWorld) (outcome : LinuxOutcome)
    (ordinary : input.state.data.regs.rax≠28) :
    AdviceOutput input outcome ↔ WideLinuxOutput input outcome := by
  refine ⟨?_,AdviceOutput.output outcome⟩
  intro transition
  cases transition with
  | output outcome previous => exact previous
  | discardSuccess rcx r11 flags number advice => exact False.elim (ordinary number)
  | discardError errno rcx r11 flags number advice valid => exact False.elim (ordinary number)

/-- Every returning advisory or output syscall has the established native result/register frame. -/
theorem advice_output_return_frame (input : Input OutputWorld) (state : MachineState)
    (world : OutputWorld) (transition : AdviceOutput input (.returned state world)) :
    ∃ result : Return, result.Valid ∧ ReturnFrame input.state.data result state.data ∧
      state.pc=input.state.pc+2 := by
  cases transition with
  | output outcome previous => exact wide_linux_output_return_frame input state world previous
  | discardSuccess rcx r11 flags number advice =>
    exact ⟨.success 0,(by change (0 : Nat)<2^63; omega),⟨rcx,r11,flags,rfl⟩,rfl⟩
  | discardError errno rcx r11 flags number advice valid =>
    exact ⟨.error errno,valid,⟨rcx,r11,flags,rfl⟩,rfl⟩

/-- The new syscall has an inhabited reply for every argument address and length. -/
theorem advice_output_available (input : Input OutputWorld)
    (number : input.state.data.regs.rax=28) (advice : input.state.data.regs.rdx=4) :
    ∃ outcome, AdviceOutput input outcome :=
  ⟨_,.discardError 22 input.state.data.regs.rcx input.state.data.regs.r11
    input.state.data.status number advice (by decide)⟩

end Mochi.Machine.Mread.Syscall
