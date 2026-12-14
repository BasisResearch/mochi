import MochiMread.ErrorStringMappedReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- A complete fitting string stays entirely buffered and preserves both external streams. -/
theorem error_string_small_mapped_world (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (resources : StringResources owned caller base stop) (text : List UInt8)
    (payload : ByteArray) (output : OutputWorld)
    (pending : StringPending owned caller base payload caller)
    (source : BytesAt caller.dmem caller.regs.rdi.toBitVec (text++[0]))
    (sourceOwned : ∀ index, index < (text++[0]).length →
      owned (caller.regs.rdi.toBitVec+BitVec.ofNat 64 index))
    (nonzero : ∀ byte, byte ∈ text → byte ≠ 0)
    (fits : payload.size+text.length≤65536) :
    Eventually stringMachine
      (ErrorStringMappedResult owned caller base stop payload text ⟨output,none⟩)
      ⟨⟨caller,base⟩,⟨output,none⟩⟩ := by
  cases text with
  | nil =>
    have empty : Mem.loadInt caller.dmem caller.regs.rdi.toBitVec 1=some 0 :=
      put_string_source_head caller.dmem caller.regs.rdi.toBitVec 0 [] source
    have completed : runsWith (optionalCpuEngine stringCpu) stop (U8Result caller caller.regs.rax) 5
        ⟨caller,base⟩ := by
      rw [string_cpu_eq]
      apply put_string_empty_exec caller base stop resources.code (by
        intro offset member
        apply resources.outside offset
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) empty resources.returnWord
    have reached := string_cpu_block_world stop _ 5 ⟨caller,base⟩ ⟨output,none⟩ rfl completed
    apply eventually_weaken stringMachine _ _ _ ?_ reached
    rintro final ⟨position,result,sameWorld⟩
    constructor
    · refine ⟨position,sameWorld,⟨caller.regs.rax.toUInt8,ByteReturn.ofWord owned result⟩,result.2.2.1,
        payload,pending.bound,?_,?_,by simp⟩
      · rw [result.2.1]
        exact pending.count
      · rw [result.2.1]
        exact pending.readable
    · intro i bounded
      rw [result.2.1]
      exact pending.mapped i bounded
  | cons byte rest =>
    let length := UInt64.ofNat payload.size
    have size : length.toNat=payload.size := by
      apply UInt64.toNat_ofNat_of_lt'
      change payload.size < 2^64
      have bound := pending.bound
      omega
    have readable : Mem.loadInt caller.dmem caller.regs.rdi.toBitVec 1=some (byte.toNat : Int) :=
      put_string_source_head caller.dmem caller.regs.rdi.toBitVec byte (rest++[0])
        (by simpa only [List.cons_append] using source)
    let enteredPost := fun state : MachineState =>
      state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
      state.data.regs=
        { caller.regs with
          r9 := byte.toUInt64
          r8 := caller.regs.rdi
          rdx := length
          r10 := UInt64.ofBitVec (base+2121648).toBitVec
          rdi := 1 }
    have entered : runsWith (optionalCpuEngine stringCpu) (base+79) enteredPost 8 ⟨caller,base⟩ := by
      rw [string_cpu_eq]
      apply put_string_nonempty_entry_exec caller base (base+79) byte length 0 enteredPost resources.code (by
        intro offset member
        have small : offset < 79 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 79 (by omega) (by decide) (by omega)) readable
        (nonzero byte (by simp)) (by simpa only [size] using pending.count)
      intro current memory vectors registers
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
    have reached := string_cpu_block_world (base+79) enteredPost 8 ⟨caller,base⟩ ⟨output,none⟩ rfl entered
    apply eventually_trans stringMachine _ _ _ reached
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
    change pc=base+79 at position
    subst pc
    change world=⟨output,none⟩ at sameWorld
    subst world
    change current.dmem=caller.dmem ∧ current.zmms=caller.zmms ∧
      current.regs=
        { caller.regs with
          r9 := byte.toUInt64
          r8 := caller.regs.rdi
          rdx := length
          r10 := UInt64.ofBitVec (base+2121648).toBitVec
          rdi := 1 } at facts
    obtain ⟨memory,vectors,registers⟩ := facts
    have frame : WordFrame caller current :=
      ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
        by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
    have input : StringLoopInput owned caller base (byte::rest) payload current := by
      refine ⟨pending.readOnly frame,?_,?_,?_,?_,?_,?_⟩
      · simpa only [memory,registers] using source
      · simpa only [registers] using sourceOwned
      · simpa only [registers] using size
      · rw [registers]
      · rw [registers]
      · rw [registers]
        exact parser_low_byte byte
    have ready := error_string_guard_loop_world owned caller current base stop resources byte rest payload
      ⟨output,none⟩ input nonzero fits rfl
    apply eventually_trans stringMachine _ _ _ ready
    intro final represented
    exact error_string_ready_return_mapped_world owned caller base stop resources payload (byte::rest)
      ⟨output,none⟩ rfl final represented

end Mochi.Machine.Mread
