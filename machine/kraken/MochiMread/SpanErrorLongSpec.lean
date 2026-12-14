import MochiMread.SpanErrorLongWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Either malformed native long-table guard selects the unchanged escaped-span error action. -/
theorem SpanLongDamageInputs.spec (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending output : ByteArray)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending)
    (tables : Mochi.Disk.R2.Read.T)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) payload tables.big)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1) :
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  have address : (UInt64.ofBitVec (base+2115808).toBitVec).toBitVec+8#64=(base+2115816).toBitVec := by
    simp only [UInt64.toBitVec_ofBitVec,Int64.toBitVec_add,
      show (2115808 : Int64).toBitVec=2115808#64 by rfl,
      show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  have sizeWord := mapped.sizeWord
  rw [address] at sizeWord
  have sizeInt := Option.some.inj (inputs.sizeWord.symm.trans sizeWord)
  have sizeEq : size.toNat=tables.big.size := by omega
  have long : 16≤tables.big.size := by have lower := inputs.long; omega
  have countWord := mapped.load_word 8 (by omega)
  have nativeWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=
      some (Mochi.Disk.rdU64 tables.big 8 : Int) := by
    simpa only [show BitVec.ofNat 64 8=8#64 by rfl] using countWord
  have countInt := Option.some.inj (inputs.headerWord.symm.trans nativeWord)
  have countEq : count.toNat=Mochi.Disk.rdU64 tables.big 8 := by omega
  have notShort : ¬tables.big.size<16 := by omega
  by_cases countBad : (size.toNat-16)/8<count.toNat
  · apply span_escape_count_error_spec tables data.regs.rdi.toNat output escaped
    rw [if_neg notShort,←sizeEq,←countEq]
    exact countBad
  · apply span_escape_row_error_spec tables data.regs.rdi.toNat output escaped
    · rw [if_neg notShort,←sizeEq,←countEq]
      omega
    · have rowBad : count.toNat/2≤data.regs.rdi.toNat%2^62 := by
        rcases inputs.invalid with impossible | bad
        · exact False.elim (countBad impossible)
        · exact bad
      simpa only [Mochi.Disk.R2.Read.esc,countEq] using rowBad

/-- Both long native span guards and their complete diagnostic refine the old mapped span action. -/
theorem span_long_damage_refines_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (size payload count : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (inputs : SpanLongDamageInputs retained owned data base size payload count pending)
    (tables : Mochi.Disk.R2.Read.T)
    (mapped : MappedBuffer data.dmem (UInt64.ofBitVec (base+2115808).toBitVec) payload tables.big)
    (escaped : data.regs.rdi.toNat/Mochi.Disk.R2.Read.esc%2==1) :
    Eventually spanErrorMachine (fun final =>
      (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run (initial.stdout++pending)=
        (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),initial.stdout++pending) ∧
      ErrorDamagedResult initial pending final) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := span_long_damage_world retained owned data base size payload count pending initial inputs
  apply eventually_weaken spanErrorMachine _ _ _ ?_ completed
  intro final result
  exact ⟨inputs.spec retained owned data base size payload count pending (initial.stdout++pending)
    tables mapped escaped,result⟩

end Mochi.Machine.Mread
