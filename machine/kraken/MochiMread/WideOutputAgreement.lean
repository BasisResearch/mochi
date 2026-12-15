import MochiMread.WideErrorMachine

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Current syscall dispatch agrees with the earlier model within its requested-count range. -/
theorem wide_output_external_iff_old (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (bounded : state.cpu.data.regs.rdx.toNat≤65536) :
    wideOutputExternal state post ↔ outputExternal state post := by
  constructor
  · rintro ⟨opcode,admission,replies⟩
    refine ⟨opcode,admission,?_⟩
    intro input current pending mode
    have count : input.state.data.regs.rdx.toNat≤65536 := by rw [current]; exact bounded
    obtain ⟨⟨outcome,transition⟩,allReplies⟩ := replies input current pending mode
    refine ⟨⟨outcome,(wide_linux_output_iff_old input outcome count).mp transition⟩,?_⟩
    intro outcome transition
    exact allReplies outcome (wide_linux_output_of_old input outcome transition)
  · rintro ⟨opcode,admission,replies⟩
    refine ⟨opcode,admission,?_⟩
    intro input current pending mode
    have count : input.state.data.regs.rdx.toNat≤65536 := by rw [current]; exact bounded
    obtain ⟨⟨outcome,transition⟩,allReplies⟩ := replies input current pending mode
    refine ⟨⟨outcome,wide_linux_output_of_old input outcome transition⟩,?_⟩
    intro outcome transition
    exact allReplies outcome ((wide_linux_output_iff_old input outcome count).mp transition)

/-- The CPU-plus-output worlds agree exactly within the earlier requested-count range. -/
theorem wide_output_machine_iff_old (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (bounded : state.cpu.data.regs.rdx.toNat≤65536) :
    wideOutputMachine state post ↔ outputMachine state post := by
  cases selected : kernelCpu state.cpu with
  | some effects => simp only [wideOutputMachine,outputMachine,worldWithCpu,selected]
  | none =>
    simp only [wideOutputMachine,outputMachine,worldWithCpu,selected]
    exact and_congr_right (fun _ => wide_output_external_iff_old state post bounded)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- The extended reader CPU worlds also agree within the earlier requested-count range. -/
theorem wide_error_machine_iff_old (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (bounded : state.cpu.data.regs.rdx.toNat≤65536) :
    wideErrorMachine state post ↔ errorMachine state post := by
  cases selected : errorCpu state.cpu with
  | some effects => simp only [wideErrorMachine,errorMachine,worldWithCpu,selected]
  | none =>
    simp only [wideErrorMachine,errorMachine,worldWithCpu,selected]
    exact and_congr_right (fun _ => wide_output_external_iff_old state post bounded)

end Mochi.Machine.Mread
