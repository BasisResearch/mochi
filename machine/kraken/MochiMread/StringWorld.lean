import MochiMread.StringEntry

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
attribute [local irreducible] runsWith

theorem runsWith_scalar_output_world (fallback : MachineState → Effects) (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine (scalarFallbackCpu fallback)) stop post fuel cpu) :
    Eventually (scalarOutputMachine fallback)
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine (scalarFallbackCpu fallback) cpu).All
          (runsWith (optionalCpuEngine (scalarFallbackCpu fallback)) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step (scalarFallbackCpu fallback) outputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- An empty string returns in the live output world with its complete buffer and streams retained. -/
theorem put_string_empty_world (data : MachineData) (base stop : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,10,128] → base+.ofNat offset ≠ stop)
    (empty : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some 0)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    Eventually (scalarOutputMachine (stepWith (fetchWith decodeStringScalar)))
      (fun final => final.cpu.pc=stop ∧ U8Result data data.regs.rax final.cpu ∧ final.world=world)
      ⟨⟨data,base⟩,world⟩ := by
  exact runsWith_scalar_output_world _ stop _ 5 ⟨data,base⟩ world live
    (put_string_empty_exec data base stop code outside empty returnWord)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.Syscall.runsWith_scalar_output_world
#print axioms Mochi.Machine.Mread.put_string_empty_world
