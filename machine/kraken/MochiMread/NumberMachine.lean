import MochiMread.NumberCpu
import MochiMread.NumberOriginalFetch
import MochiMread.StringWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The established kernel dispatcher with the additional emitted number-output forms. -/
def numberCpu : MachineState → Option Effects :=
  scalarFallbackCpu (stepWith (fetchWith decodeNumberScalar))

/-- The unchanged Linux output world combined with the additional pinned instruction effects. -/
def numberMachine : WorldState ProcessWorld → (WorldState ProcessWorld → Prop) → Prop :=
  scalarOutputMachine (stepWith (fetchWith decodeNumberScalar))

theorem number_scalar_executor : ReaderScalarExecutor (optionalCpuEngine numberCpu) :=
  scalar_fallback_executor _

/-- Actual extra instruction bytes provide their full pinned Kraken continuation. -/
theorem put_number_extra_exec (data : MachineData) (base stop : Int64) (offset : Nat)
    (decoded : Decoded) (fuel : Nat) (post : MachineState → Prop)
    (site : offset ∈ [10,87,195]) (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : base+Int64.ofNat offset ≠ stop)
    (fetched : fetchWith decodeNumberScalar data.dmem (base+Int64.ofNat offset)=some decoded)
    (next : (instruction decoded ⟨data,base+Int64.ofNat offset⟩).All
      (runsWith (optionalCpuEngine numberCpu) stop post fuel)) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat offset⟩ := by
  apply runsWith_summary outside
  change (optionalCpuEngine (scalarFallbackCpu (stepWith (fetchWith decodeNumberScalar)))
    ⟨data,base+Int64.ofNat offset⟩).All _
  rw [put_number_fallback _ data base offset site code]
  simpa only [stepWith,fetched] using next

/-- Established Linux output transitions retain their complete postconditions. -/
theorem number_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : outputMachine state post) : numberMachine state post :=
  scalar_output_step_refines _ state post completed

/-- A finite CPU block retains its entire live external world. -/
theorem number_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine numberCpu) stop post fuel cpu) :
    Eventually numberMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world)
      ⟨cpu,world⟩ := runsWith_scalar_output_world _ stop post fuel cpu world live completed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_scalar_executor
#print axioms Mochi.Machine.Mread.put_number_extra_exec
#print axioms Mochi.Machine.Mread.number_output_step
#print axioms Mochi.Machine.Mread.number_cpu_block_world
