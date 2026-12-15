import MochiMread.WideOutputMachine
import MochiMread.SyscallFetch

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Any current write opcode dispatches all admitted kernel replies. -/
theorem wide_output_write_step_at (data : MachineData) (pc : Int64) (world : ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (live : world.status=none)
    (opcode : fetch data.dmem pc=true) (number : data.regs.rax=1)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,pc⟩ ∧ input.pending=world.output ∧ Admitted input)
    (next : ∀ input : Input OutputWorld, input.state=⟨data,pc⟩ →
      input.pending=world.output → Admitted input →
      ∀ outcome, WideLinuxOutput input outcome → post (completeKernel ⟨data,pc⟩ outcome)) :
    wideOutputMachine ⟨⟨data,pc⟩,world⟩ post := by
  refine ⟨live,?_⟩
  simp only [worldWithCpu,kernel_cpu_current_syscall ⟨data,pc⟩ opcode]
  refine ⟨opcode,admission,?_⟩
  intro input current pending mode
  refine ⟨wide_linux_output_write_available input ?_,next input current pending mode⟩
  simpa only [current] using number

/-- Every admitted current exit_group terminates with its actual byte-sized status. -/
theorem wide_output_exit_step_at (data : MachineData) (pc : Int64) (world : ProcessWorld)
    (live : world.status=none) (opcode : fetch data.dmem pc=true)
    (number : data.regs.rax=231)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,pc⟩ ∧ input.pending=world.output ∧ Admitted input) :
    wideOutputMachine ⟨⟨data,pc⟩,world⟩
      (fun final => final.world.status=some (data.regs.rdi.toNat%256) ∧
        final.world.output=world.output ∧ final.cpu=⟨data,pc⟩) := by
  refine ⟨live,?_⟩
  simp only [worldWithCpu,kernel_cpu_current_syscall ⟨data,pc⟩ opcode]
  refine ⟨opcode,admission,?_⟩
  intro input current pending mode
  refine ⟨wide_linux_output_exit_available input ?_,?_⟩
  · simpa only [current] using number
  · intro outcome transition
    cases transition with
    | writeSuccess fd chunk rcx r11 flags callNumber =>
      have impossible : (231 : UInt64)=1 := by simpa only [current,number] using callNumber
      exact False.elim ((by decide : (231 : UInt64) ≠ 1) impossible)
    | writeError errno rcx r11 flags callNumber =>
      have impossible : (231 : UInt64)=1 := by simpa only [current,number] using callNumber
      exact False.elim ((by decide : (231 : UInt64) ≠ 1) impossible)
    | exitGroup callNumber =>
      change some (input.state.data.regs.rdi.toNat%256)=some (data.regs.rdi.toNat%256) ∧
        input.pending=world.output ∧ (⟨data,pc⟩ : MachineState)=⟨data,pc⟩
      exact ⟨by rw [current],pending,rfl⟩

end Mochi.Machine.Mread.Syscall
