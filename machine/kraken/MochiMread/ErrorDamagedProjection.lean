import MochiMread.ErrorDamagedComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The native fixed damaged-table handler's exact success and I/O-failure observations. -/
def ErrorDamagedResult (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (final.world.status=some 4 ∧
    final.world.output.stdout.toList=initial.stdout.toList++payload.toList ∧
    final.world.output.stderr.toList=initial.stderr.toList++(errorDiagnosticBytes++[10])) ∨
  (final.world.status=some 3 ∧
    final.world.output.stdout.toList=initial.stdout.toList++payload.toList ∧
    ∃ sent, sent≤errorDiagnosticBytes.length+1 ∧
      final.world.output.stderr.toList=initial.stderr.toList++(errorDiagnosticBytes++[10]).take sent) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList++payload.toList.take sent)

/-- The actual wrapper arguments and native32-bit save establish status4. -/
theorem damaged_requested_status (data : MachineData) (base : Int64) :
    die3ExitStatus (die3PrologueData (damagedDie3Data data base))=4 := by
  apply die3_exit_status_four
  rw [die3_prologue_registers,damaged_die3_arguments]
  rfl

/-- The wrapper-specific result equals the established whole native fixed-string contract. -/
theorem damaged_fixed_result (data : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (final : WorldState ProcessWorld) :
    ErrorFixedResult (die3PrologueData (damagedDie3Data data base)) initial payload errorDiagnosticBytes final ↔
      ErrorDamagedResult initial payload final := by
  simp only [ErrorFixedResult,ErrorDamagedResult,damaged_requested_status]

/-- Initial wrapper bytes/stack and the explicit two-CALL RAM update's handler resources. -/
structure DamagedResources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerDamagedBytes
  helper : BytesAt data.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes
  helperOwned : ∀ i, i<readerDieBytes.length →
    owned ((base+Int64.ofInt (-16)).toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i<8 → p≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  slots : ∀ offset : Nat, offset ∈ [8,16] →
    ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=some old
  handler : ErrorInitialFixedInputs owned (damagedDie3Data data base)
    (base+Int64.ofInt (-176)) payload errorDiagnosticBytes

/-- The complete damaged handler refines its exact message and requested status with explicit I/O failures. -/
theorem damaged_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    Eventually errorMachine (ErrorDamagedResult initial payload)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  obtain ⟨old8,slot8⟩ := resources.slots 8 (by decide)
  obtain ⟨old16,slot16⟩ := resources.slots 16 (by decide)
  have finished := damaged_complete_world owned data base payload initial old8 old16
    resources.code resources.helper resources.helperOwned resources.separate slot8 slot16 resources.handler
  apply eventually_weaken errorMachine _ _ _ ?_ finished
  intro final result
  exact (damaged_fixed_result data base initial payload final).mp result

/-- Every finite CPU/Linux prefix of both native wrappers and the complete diagnostic is safe. -/
theorem damaged_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    ∀ count, safePrefix errorMachine (ErrorDamagedResult initial payload) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (damaged_world owned data base payload initial resources)

/-- The complete native damaged handler has an inhabited final result. -/
theorem damaged_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedResources owned data base payload) :
    ∃ final, ErrorDamagedResult initial payload final :=
  error_eventually_witness _ _ (damaged_world owned data base payload initial resources)

/-- A status4 completion has the unchanged Lean error value, retained logical stdout and exact diagnostic line. -/
theorem damaged_native_spec (α : Type) (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld) (result : ErrorDamagedResult initial payload final)
    (status : final.world.status=some 4) :
    (Mochi.Disk.R2.Read.damaged (α := α)).run (initial.stdout++payload)=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++payload) ∧
    final.world.output.stdout.toList=(initial.stdout++payload).toList ∧
    final.world.output.stderr.toList=
      initial.stderr.toList++(Mochi.Disk.R2.Read.damagedMsg.toUTF8.toList++[10]) := by
  rcases result with ⟨requested,stdout,stderr⟩ | ⟨failed,rest⟩ | ⟨failed,rest⟩
  · refine ⟨error_damaged_spec α _,?_,?_⟩
    · simpa only [Mochi.Impl.BA.toList_data,ByteArray.toList_data_append] using stdout
    · simpa only [error_diagnostic_spec] using stderr
  all_goals
    have impossible : (some 3 : Option Nat)=some 4 := failed.symm.trans status
    cases impossible

end Mochi.Machine.Mread
