import MochiMread.ErrorInitialMemoryFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Complete damaged-handler resources expressed solely over original RAM and deterministic register projections. -/
structure DamagedInitialResources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerDamagedBytes
  helper : BytesAt data.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes
  helperOwned : ∀ i, i<readerDieBytes.length →
    owned ((base+Int64.ofInt (-16)).toBitVec+BitVec.ofNat 64 i)
  slots : ∀ offset : Nat, offset ∈ [8,16] →
    ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=some old
  handler : ErrorInitialFixedInputs owned {data with regs := (damagedDie3Data data base).regs}
    (base+Int64.ofInt (-176)) payload errorDiagnosticBytes
  separate : ∀ p, ErrorInitialRead owned {data with regs := (damagedDie3Data data base).regs}
      (base+Int64.ofInt (-176)) p → ∀ offset : Nat, offset ∈ [8,16] → ∀ i, i<8 →
      p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i

/-- The actual two return-word stores derive the established wrapper/body resources from original RAM. -/
theorem damaged_initial_resources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (inputs : DamagedInitialResources owned data base payload) :
    DamagedResources owned data base payload := by
  let projected : MachineData := {data with regs := (damagedDie3Data data base).regs}
  let entry := base+Int64.ofInt (-176)
  have frame : ∀ p, ErrorInitialRead owned projected entry p →
      (damagedDie3Data data base).dmem.get? p=projected.dmem.get? p :=
    damaged_die3_memory_frame (ErrorInitialRead owned projected entry) data base inputs.separate
  refine ⟨inputs.code,inputs.helper,inputs.helperOwned,?_,inputs.slots,?_⟩
  · intro p member i bounded
    exact inputs.separate p (Or.inl (Or.inl member)) 8 (by decide) i bounded
  · exact ErrorInitialFixedInputs.memoryFrame owned projected (damagedDie3Data data base)
      entry payload errorDiagnosticBytes inputs.handler frame rfl

/-- The complete native handler executes using initial RAM with both wrapper stores derived. -/
theorem damaged_initial_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    Eventually errorMachine (ErrorDamagedResult initial payload)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  damaged_world owned data base payload initial (damaged_initial_resources owned data base payload resources)

/-- Every finite CPU or Linux prefix is safe from the complete original-RAM precondition. -/
theorem damaged_initial_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    ∀ count, safePrefix errorMachine (ErrorDamagedResult initial payload) count
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (damaged_initial_world owned data base payload initial resources)

/-- A complete native exit result is inhabited from the original RAM resources. -/
theorem damaged_initial_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (initial : OutputWorld)
    (resources : DamagedInitialResources owned data base payload) :
    ∃ final, ErrorDamagedResult initial payload final :=
  error_eventually_witness _ _ (damaged_initial_world owned data base payload initial resources)

end Mochi.Machine.Mread
