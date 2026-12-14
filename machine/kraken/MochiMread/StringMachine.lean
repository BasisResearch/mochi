import MochiMread.StringLoopCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The established kernel dispatcher with the proved additional scalar forms. -/
def stringCpu : MachineState → Option Effects :=
  scalarFallbackCpu (stepWith (fetchWith decodeStringScalar))

/-- The live Linux output world for the current string instruction stream. -/
def stringMachine : WorldState ProcessWorld → (WorldState ProcessWorld → Prop) → Prop :=
  scalarOutputMachine (stepWith (fetchWith decodeStringScalar))

theorem string_cpu_eq : stringCpu=scalarFallbackCpu (stepWith (fetchWith decodeStringScalar)) := rfl

theorem string_machine_eq : stringMachine=scalarOutputMachine (stepWith (fetchWith decodeStringScalar)) := rfl

/-- Existing scalar and division blocks retain their exact original effects. -/
theorem string_scalar_executor : ReaderScalarExecutor (optionalCpuEngine stringCpu) :=
  scalar_fallback_executor _

/-- Established output transitions retain their full postconditions in this world. -/
theorem string_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : outputMachine state post) : stringMachine state post :=
  scalar_output_step_refines _ state post completed

/-- A finite CPU block retains its live external state. -/
theorem string_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine stringCpu) stop post fuel cpu) :
    Eventually stringMachine
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  runsWith_scalar_output_world _ stop post fuel cpu world live completed


theorem put_string_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+144⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually stringMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+129⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine stringCpu) (base+144) preparedPost 4 ⟨data,base+129⟩ := by
    apply put_string_exit_prepare_exec (optionalCpuEngine stringCpu) string_scalar_executor
      data base (base+144) 0 preparedPost code (by
        intro offset member
        have small : offset < 144 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 144 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := string_cpu_block_world (base+144) preparedPost 4 ⟨data,base+129⟩ world live prepared
  apply eventually_trans stringMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+144 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec putStringBytes := by simpa only [memory] using code
  have exited := output_exit_step_at current (base+144) world live (put_string_syscall_fetch_144 current.dmem base currentCode)
    number (admission current)
  refine .step _ _ (string_output_step _ _ exited) ?_
  rintro final ⟨terminal,sameOutput,sameCpu⟩
  exact .done final ⟨by
    simpa only [status,show (3 : UInt64).toNat%256=3 by decide] using terminal,sameOutput⟩


theorem put_string_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+144⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually stringMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+101⟩,world⟩ := by
  let testedPost := fun state : MachineState => state.data.dmem=data.dmem
  have tested : runsWith (optionalCpuEngine stringCpu) (base+129) testedPost 2 ⟨data,base+101⟩ := by
    apply put_string_response_exec (optionalCpuEngine stringCpu) string_scalar_executor data base (base+129)
      0 testedPost code ⟨relative_pc_ne base 101 129 (by decide) (by decide) (by decide),
        relative_pc_ne base 104 129 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simp only [bad,↓reduceIte,runsWith]
    exact memory
  have reached := string_cpu_block_world (base+129) testedPost 2 ⟨data,base+101⟩ world live tested
  apply eventually_trans stringMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+129 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  exact put_string_exit_world current base world live (by simpa only [memory] using code) admission


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.string_cpu_eq
#print axioms Mochi.Machine.Mread.string_machine_eq
#print axioms Mochi.Machine.Mread.string_scalar_executor
#print axioms Mochi.Machine.Mread.string_output_step
#print axioms Mochi.Machine.Mread.string_cpu_block_world
#print axioms Mochi.Machine.Mread.put_string_exit_world
#print axioms Mochi.Machine.Mread.put_string_bad_response_world
