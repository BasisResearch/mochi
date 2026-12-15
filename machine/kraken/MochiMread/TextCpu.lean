import MochiMread.TextLogic
import MochiMread.TextBitFetch
import MochiMread.SpanErrorReset
import MochiMread.AdviceWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Decode the register bit test and additional scalar forms at unsupported boundaries. -/
def textFallback (state : MachineState) : Effects :=
  if textBitTestFetch state.data.dmem state.pc then textBitTestInstruction state
  else stepWith (fetchWith decodeTextLogic) state

/-- Retain the diagnostic, numeric, string and span engines before the text extension. -/
def textCpu : MachineState → Option Effects :=
  unsupportedFallbackCpu spanErrorCpu textFallback

def textMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu textCpu adviceExternal state post

def textNarrowMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu textCpu outputExternal state post

theorem text_span_cpu_runs (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (state : MachineState)
    (completed : runsWith (optionalCpuEngine spanErrorCpu) stop post fuel state) :
    runsWith (optionalCpuEngine textCpu) stop post fuel state :=
  unsupported_runs spanErrorCpu textFallback stop post fuel state completed

theorem text_advice_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : adviceMachine state post) : textMachine state post := by
  refine ⟨completed.1,?_⟩
  apply unsupported_world_refines spanErrorCpu textFallback adviceExternal state post
  exact unsupported_world_refines errorCpu spanErrorFallback adviceExternal state post completed.2

theorem text_advice_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually adviceMachine post state) : Eventually textMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current middle transition next induction =>
    exact .step current middle (text_advice_step current middle transition) induction

theorem text_span_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : spanErrorMachine state post) : textNarrowMachine state post :=
  ⟨completed.1,unsupported_world_refines spanErrorCpu textFallback outputExternal state post completed.2⟩

theorem text_span_output_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually spanErrorMachine post state) : Eventually textNarrowMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current middle transition next induction =>
    exact .step current middle (text_span_output_step current middle transition) induction

theorem text_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine textCpu) stop post fuel cpu) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world)
      ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine textCpu cpu).All
          (runsWith (optionalCpuEngine textCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step textCpu adviceExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

end Mochi.Machine.Mread
