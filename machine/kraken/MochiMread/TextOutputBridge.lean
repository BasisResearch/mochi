import MochiMread.TextEscapedWholeRefines
import MochiMread.TextEscapedRawChunks

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The output relations agree when each actual write uses the original requested-count bound. -/
theorem wide_linux_output_write_bound_iff_old (input : Input OutputWorld) (outcome : LinuxOutcome)
    (bounded : input.state.data.regs.rax=1 → input.state.data.regs.rdx.toNat≤65536) :
    WideLinuxOutput input outcome ↔ LinuxOutput input outcome := by
  refine ⟨?_,wide_linux_output_of_old input outcome⟩
  intro transition
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    exact .writeSuccess fd chunk rcx r11 flags number descriptor output count (bounded number) user bytes
  | writeError errno rcx r11 flags number valid => exact .writeError errno rcx r11 flags number valid
  | exitGroup number => exact .exitGroup number

theorem output_external_wide_write_bound (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop)
    (bounded : state.cpu.data.regs.rax=1 → state.cpu.data.regs.rdx.toNat≤65536)
    (completed : outputExternal state post) : wideOutputExternal state post := by
  obtain ⟨opcode,admission,replies⟩ := completed
  refine ⟨opcode,admission,?_⟩
  intro input current pending mode
  have count : input.state.data.regs.rax=1 → input.state.data.regs.rdx.toNat≤65536 := by
    rw [current]
    exact bounded
  obtain ⟨⟨outcome,transition⟩,allReplies⟩ := replies input current pending mode
  refine ⟨⟨outcome,wide_linux_output_of_old input outcome transition⟩,?_⟩
  intro outcome transition
  exact allReplies outcome ((wide_linux_output_write_bound_iff_old input outcome count).mp transition)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- An actual bounded output step retains all replies in the shared text/advice process model. -/
theorem text_output_step_write_bound (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop)
    (bounded : kernelCpu state.cpu=none → state.cpu.data.regs.rax=1 →
      state.cpu.data.regs.rdx.toNat≤65536)
    (completed : outputMachine state post) : textMachine state post := by
  apply text_wide_output_step state post
  refine ⟨completed.1,?_⟩
  cases selected : kernelCpu state.cpu with
  | some effects => simpa only [worldWithCpu,selected] using completed.2
  | none =>
    have external : outputExternal state post := by
      simpa only [worldWithCpu,selected] using completed.2
    simpa only [worldWithCpu,selected] using
      output_external_wide_write_bound state post (bounded selected) external

theorem text_output_exit_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (number : state.cpu.data.regs.rax=231) (completed : outputMachine state post) : textMachine state post := by
  apply text_output_step_write_bound state post _ completed
  intro external write
  have impossible : (231 : UInt64)=1 := number.symm.trans write
  exact False.elim ((by decide : (231 : UInt64)≠1) impossible)

theorem text_kernel_cpu_runs (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (state : MachineState) (completed : runsWith (optionalCpuEngine kernelCpu) stop post fuel state) :
    runsWith (optionalCpuEngine textCpu) stop post fuel state :=
  text_error_cpu_runs stop post fuel state
    (unsupported_runs stringCpu (stepWith (fetchWith decodeErrorScalar)) stop post fuel state
      (scalar_fallback_runs (stepWith (fetchWith decodeStringScalar)) stop post fuel state completed))

theorem text_kernel_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine kernelCpu) stop post fuel cpu) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  text_cpu_block_world stop post fuel cpu world live (text_kernel_cpu_runs stop post fuel cpu completed)

theorem text_error_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine errorCpu) stop post fuel cpu) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  text_cpu_block_world stop post fuel cpu world live (text_error_cpu_runs stop post fuel cpu completed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.Syscall.wide_linux_output_write_bound_iff_old
#print axioms Mochi.Machine.Mread.Syscall.output_external_wide_write_bound
#print axioms Mochi.Machine.Mread.text_output_step_write_bound
#print axioms Mochi.Machine.Mread.text_output_exit_step
#print axioms Mochi.Machine.Mread.text_kernel_cpu_runs
#print axioms Mochi.Machine.Mread.text_kernel_cpu_block_world
#print axioms Mochi.Machine.Mread.text_error_cpu_block_world
