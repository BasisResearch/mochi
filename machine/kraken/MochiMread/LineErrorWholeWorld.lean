import MochiMread.LineErrorDamageWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Exact line interval and old action on return, or the complete native reversed-interval diagnostic. -/
def LineWorldResult (retained : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (data : MachineData) (stop : Int64) (pending : ByteArray) (initial : OutputWorld)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world=⟨initial,none⟩ ∧ ∃ start finish,
    (Mochi.Disk.R2.Read.lineOf tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (start,finish),initial.stdout++pending) ∧
    LineReturn retained data start finish final.cpu) ∨
  ((Mochi.Disk.R2.Read.lineOf tables data.regs.rdi.toNat).run (initial.stdout++pending)=
    (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
    ErrorDamagedResult initial pending final)

/-- Every admitted mapped line executes its complete native return or diagnostic and the unchanged Lean action. -/
theorem line_complete_world (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending) :
    Eventually errorMachine (LineWorldResult retained tables data stop pending initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  by_cases ordered : (if data.regs.rdi.toNat==0 then 0 else
      Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1)))≤
        Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)
  · obtain ⟨oldStart,startWritable⟩ := inputs.startWritable
    obtain ⟨oldEnd,endWritable⟩ := inputs.endWritable
    obtain ⟨oldSlot,slot⟩ := inputs.slot
    have completed := reader_line_refines_exec _ error_scalar_executor retained tables (initial.stdout++pending)
      payload data base stop oldStart oldEnd oldSlot inputs.mapped inputs.code inputs.helper inputs.codeOwned
      inputs.helperOwned inputs.stackOwned inputs.structureOwned inputs.payloadOwned inputs.startDisjoint
      inputs.endDisjoint inputs.slotDisjoint inputs.outputDisjoint inputs.startSlotDisjoint inputs.endSlotDisjoint
      inputs.outside inputs.helperOutside inputs.bounded ordered startWritable endWritable slot inputs.returnWord
    have reached := error_cpu_block_world _ _ 44 _ ⟨initial,none⟩ rfl completed
    apply eventually_weaken errorMachine _ _ _ ?_ reached
    rintro final ⟨position,⟨returned,specification⟩,sameWorld⟩
    refine Or.inl ⟨position,sameWorld,_,_,specification,returned⟩
  · have reversed : Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)<
        if data.regs.rdi.toNat==0 then 0 else
          Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1)) := by omega
    have completed := line_damage_world retained owned tables payload data base stop pending initial inputs reversed
    have specification := reader_line_damaged_spec tables data.regs.rdi.toNat (initial.stdout++pending) reversed
    apply eventually_weaken errorMachine _ _ _ ?_ completed
    intro final result
    exact Or.inr ⟨specification,result⟩

/-- Every finite CPU/Linux prefix of every admitted mapped line branch is safe. -/
theorem line_complete_safe (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending) :
    ∀ steps, safePrefix errorMachine (LineWorldResult retained tables data stop pending initial) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (line_complete_world retained owned tables payload data base stop pending initial inputs)

/-- Every admitted mapped line has an inhabited native return or diagnostic result. -/
theorem line_complete_witness (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending) :
    ∃ final, LineWorldResult retained tables data stop pending initial final :=
  error_eventually_witness _ _
    (line_complete_world retained owned tables payload data base stop pending initial inputs)

end Mochi.Machine.Mread
