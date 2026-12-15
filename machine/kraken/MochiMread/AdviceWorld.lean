import MochiMread.AdviceOutput

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Kernel dispatch including cache-drop advice, with the same inhabited hardware-entry contract. -/
def adviceExternal (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  Syscall.fetch state.cpu.data.dmem state.cpu.pc=true ∧
  (∃ input : Input OutputWorld,
    input.state=state.cpu ∧ input.pending=state.world.output ∧ Admitted input) ∧
  ∀ input : Input OutputWorld, input.state=state.cpu → input.pending=state.world.output → Admitted input →
    (∃ outcome, AdviceOutput input outcome) ∧
    ∀ outcome, AdviceOutput input outcome → post (completeKernel state.cpu outcome)

/-- The established reader CPU with Linux output and cache-drop advice. -/
def adviceMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu errorCpu adviceExternal state post

/-- Existing admitted output steps establish the same postcondition in the advisory syscall extension. -/
theorem advice_external_refines (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : wideOutputExternal state post) : adviceExternal state post := by
  obtain ⟨opcode,admission,replies⟩ := completed
  refine ⟨opcode,admission,?_⟩
  intro input current pending mode
  obtain ⟨⟨firstOutcome,firstReply⟩,allReplies⟩ := replies input current pending mode
  have previousNumber := wide_linux_output_number input firstOutcome firstReply
  have ordinary : input.state.data.regs.rax≠28 := by
    rcases previousNumber with one | exit
    · rw [one]
      decide
    · rw [exit]
      decide
  refine ⟨⟨firstOutcome,.output firstOutcome firstReply⟩,?_⟩
  intro outcome transition
  exact allReplies outcome ((advice_output_iff_wide input outcome ordinary).mp transition)

/-- Every existing larger-request reader step retains its exact postcondition. -/
theorem advice_wide_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : wideErrorMachine state post) : adviceMachine state post := by
  refine ⟨completed.1,?_⟩
  cases selected : errorCpu state.cpu with
  | some effects => simpa only [worldWithCpu,selected] using completed.2
  | none =>
    have external : wideOutputExternal state post := by
      simpa only [worldWithCpu,selected] using completed.2
    simpa only [worldWithCpu,selected] using advice_external_refines state post external

/-- All complete previously proved larger-request executions remain valid with advice enabled. -/
theorem advice_wide_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually wideErrorMachine post state) : Eventually adviceMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current middle transition next induction =>
    exact .step current middle (advice_wide_step current middle transition) induction

end Mochi.Machine.Mread
