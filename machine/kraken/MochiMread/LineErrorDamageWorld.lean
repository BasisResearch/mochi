import MochiMread.LineErrorInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Every reversed admitted line interval executes its actual reads, stores, guard and complete diagnostic. -/
theorem line_damage_world (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending)
    (reversed : Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)<
      if data.regs.rdi.toNat==0 then 0 else
        Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1))) :
    Eventually errorMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have positive : 0<data.regs.rdi.toNat := by
    by_cases large : 0<data.regs.rdi.toNat
    · exact large
    · have zero : data.regs.rdi.toNat=0 := by omega
      rw [zero] at reversed
      simp only [beq_self_eq_true,↓reduceIte] at reversed
      omega
  have reversedCells : Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)<
      Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1)) := by
    simpa [show data.regs.rdi.toNat≠0 by omega] using reversed
  let start := (Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1))).toUInt64
  have startEq : start.toNat=Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1)) := by
    rw [show start=(Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1))).toUInt64 by rfl,
      Nat.toUInt64_eq,UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (reader_line_cell_bound tables.chg _)
  let damage := base-896
  let projected := lineDamageProjection data
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  obtain ⟨oldStart,startWritable⟩ := inputs.startWritable
  obtain ⟨oldEnd,endWritable⟩ := inputs.endWritable
  obtain ⟨oldSlot,slot⟩ := inputs.slot
  have completed : runsWith (optionalCpuEngine errorCpu) damage post 44 ⟨data,base⟩ := by
    apply line_error_mapped_checkpoint_exec _ error_scalar_executor retained tables payload data base damage
      oldStart oldEnd oldSlot 3 post inputs.mapped inputs.code inputs.helper inputs.codeOwned
      inputs.helperOwned inputs.structureOwned inputs.payloadOwned inputs.startDisjoint inputs.endDisjoint
      inputs.slotDisjoint inputs.outputDisjoint inputs.startSlotDisjoint inputs.endSlotDisjoint
      (line_error_damage_outside base) (line_error_damage_helper_outside base) positive inputs.bounded
      startWritable endWritable slot
    intro current kept vectors stack value startPointer startWord endWord nextSlot
    obtain ⟨nextValue,nextLoaded⟩ := nextSlot
    have currentCode := bytesAt_frame kept inputs.codeOwned inputs.code
    apply reader_line_compare_exec _ error_scalar_executor current base damage start 1 post currentCode
      ⟨line_error_damage_outside base 113 (by decide),line_error_damage_outside base 116 (by decide)⟩
      (by simpa only [startPointer,startEq] using startWord)
    intro compared memory sameVectors registers
    have guard : current.regs.rax.toNat<start.toNat := by
      simpa only [value,startEq] using reversedCells
    simp only [guard,↓reduceIte]
    apply reader_line_call_189_exec _ error_scalar_executor compared base damage nextValue 0 post
      (by simpa only [memory] using currentCode) (line_error_damage_outside base 189 (by decide))
      (by simpa only [memory,registers] using nextLoaded)
    have callFrame := nearCallData_memory retained compared (base+194) (by
      simpa only [registers,stack] using inputs.slotDisjoint)
    have frame : ∀ p, DamagedInitialRead owned projected damage p →
        (nearCallData compared (base+194)).dmem.get? p=projected.dmem.get? p := by
      intro p member
      have selected := inputs.handlerOwned p member
      exact (callFrame p selected).trans
        ((congrArg (fun mem => mem.get? p) memory).trans (kept p selected))
    have calledStack : (nearCallData compared (base+194)).regs.rsp=projected.regs.rsp := by
      simp only [nearCallData,eqCallData,projected,lineDamageProjection,registers,stack]
    have ready := DamagedInitialResources.stackFrame owned projected
      (nearCallData compared (base+194)) damage pending inputs.handler frame calledStack
    change runsWith (optionalCpuEngine errorCpu) damage post 0
      ⟨nearCallData compared (base+194),damage⟩
    rw [runsWith,if_pos rfl]
    exact ready
  have reached := error_cpu_block_world _ _ 44 _ ⟨initial,none⟩ rfl completed
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,resources,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact damaged_initial_world owned current damage pending initial resources

/-- Every finite CPU/Linux prefix of the native reversed-line diagnostic path is safe. -/
theorem line_damage_safe (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending)
    (reversed : Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)<
      if data.regs.rdi.toNat==0 then 0 else
        Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1))) :
    ∀ steps, safePrefix errorMachine (ErrorDamagedResult initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (line_damage_world retained owned tables payload data base stop pending initial inputs reversed)

/-- Every reversed admitted line interval has an inhabited native diagnostic result. -/
theorem line_damage_witness (retained owned : BitVec 64 → Prop) (tables : Mochi.Disk.R2.Read.T)
    (payload : UInt64) (data : MachineData) (base stop : Int64) (pending : ByteArray)
    (initial : OutputWorld)
    (inputs : LineWorldInputs retained owned tables payload data base stop pending)
    (reversed : Mochi.Disk.R2.Read.cell tables.chg (5*data.regs.rdi.toNat)<
      if data.regs.rdi.toNat==0 then 0 else
        Mochi.Disk.R2.Read.cell tables.chg (5*(data.regs.rdi.toNat-1))) :
    ∃ final, ErrorDamagedResult initial pending final :=
  error_eventually_witness _ _
    (line_damage_world retained owned tables payload data base stop pending initial inputs reversed)

end Mochi.Machine.Mread
