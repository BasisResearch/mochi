import MochiMread.SpanErrorCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem span_error_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : spanErrorMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : spanErrorCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

theorem span_error_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually spanErrorMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := span_error_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread
