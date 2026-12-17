import MochiMread.TextDiagnosticDamaged

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_span_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine spanErrorCpu) stop post fuel cpu) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  text_cpu_block_world stop post fuel cpu world live (text_span_cpu_runs stop post fuel cpu completed)

theorem text_damaged_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    Eventually textMachine (ErrorDamagedResult initial payload)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old8,slot8⟩ := resources.slots 8 (by decide)
  obtain ⟨old16,slot16⟩ := resources.slots 16 (by decide)
  have finished := text_damaged_complete_world owned data base payload initial old8 old16
    resources.code resources.helper resources.helperOwned resources.separate slot8 slot16 resources.handler
  apply eventually_weaken textMachine _ _ _ ?_ finished
  intro final result
  exact (damaged_fixed_result data base initial payload final).mp result

theorem text_damaged_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    ∀ count, safePrefix textMachine (ErrorDamagedResult initial payload) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_damaged_world owned data base payload initial resources)

theorem text_damaged_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    ∃ final, ErrorDamagedResult initial payload final :=
  text_eventually_witness _ _ (text_damaged_world owned data base payload initial resources)

theorem text_damaged_initial_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    Eventually textMachine (ErrorDamagedResult initial payload)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  text_damaged_world owned data base payload initial (damaged_initial_resources owned data base payload resources)

theorem text_damaged_initial_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    ∀ count, safePrefix textMachine (ErrorDamagedResult initial payload) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_damaged_initial_world owned data base payload initial resources)

theorem text_damaged_initial_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    ∃ final, ErrorDamagedResult initial payload final :=
  text_eventually_witness _ _ (text_damaged_initial_world owned data base payload initial resources)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_span_cpu_block_world
#print axioms Mochi.Machine.Mread.text_damaged_world
#print axioms Mochi.Machine.Mread.text_damaged_safe
#print axioms Mochi.Machine.Mread.text_damaged_witness
#print axioms Mochi.Machine.Mread.text_damaged_initial_world
#print axioms Mochi.Machine.Mread.text_damaged_initial_safe
#print axioms Mochi.Machine.Mread.text_damaged_initial_witness
