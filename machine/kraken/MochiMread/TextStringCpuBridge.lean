import MochiMread.TextErrorWriteComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem text_string_cpu_runs (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (state : MachineState) (completed : runsWith (optionalCpuEngine stringCpu) stop post fuel state) :
    runsWith (optionalCpuEngine textCpu) stop post fuel state :=
  text_error_cpu_runs stop post fuel state
    (unsupported_runs stringCpu (stepWith (fetchWith decodeErrorScalar)) stop post fuel state completed)

theorem text_string_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine stringCpu) stop post fuel cpu) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  text_cpu_block_world stop post fuel cpu world live (text_string_cpu_runs stop post fuel cpu completed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_string_cpu_runs
#print axioms Mochi.Machine.Mread.text_string_cpu_block_world
