import MochiMread.SpanEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual size guard selects its damaged or continuing program counter. -/
theorem span_small_16_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+16≠stop ∧ base+20≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdx.toNat≤7 then 184 else 26)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+16⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_16 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_20 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rdx.toBitVec-7#64=0#64 ↔ data.regs.rdx.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : (data.regs.rdx.toNat<7 ∨ data.regs.rdx.toBitVec-7#64=0#64) ↔
      data.regs.rdx.toNat≤7 := by
    rw [equal]
    omega
  by_cases small : data.regs.rdx.toNat≤7
  all_goals
    simp only [guard,small,↓reduceIte,Effects.All]
    have next := resume
    simp only [small,↓reduceIte] at next
    apply next <;> rfl

/-- The actual size guard selects its damaged or continuing program counter. -/
theorem span_small_30_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+30≠stop ∧ base+34≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r10.toNat≤7 then 184 else 40)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_30 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_34 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.r10.toBitVec-7#64=0#64 ↔ data.regs.r10.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : (data.regs.r10.toNat<7 ∨ data.regs.r10.toBitVec-7#64=0#64) ↔
      data.regs.r10.toNat≤7 := by
    rw [equal]
    omega
  by_cases small : data.regs.r10.toNat≤7
  all_goals
    simp only [guard,small,↓reduceIte,Effects.All]
    have next := resume
    simp only [small,↓reduceIte] at next
    apply next <;> rfl

/-- The actual LEA computes the native wrapped remaining length. -/
theorem span_remaining_26_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes) (outside : base+26≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r10 := data.regs.rdx-8} →
      runsWith execute stop post fuel ⟨current,base+30⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+26⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_26 _ base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · have subtract : data.regs.rdx+18446744073709551608=data.regs.rdx-8 := by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_sub,UInt64.toBitVec_add]
      change data.regs.rdx.toBitVec+18446744073709551608#64=data.regs.rdx.toBitVec-8#64
      rw [BitVec.sub_eq_add_neg]
      rfl
    simp only [subtract]

/-- The emitted unsigned count comparison retains all data registers. -/
theorem span_count_65_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+65≠stop ∧ base+68≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdx.toNat<data.regs.rax.toNat then 184 else 70)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+65⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_65 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_68 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

/-- The emitted unsigned count comparison retains all data registers. -/
theorem span_count_86_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+86≠stop ∧ base+89≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat≤data.regs.rdx.toNat then 184 else 91)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+86⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_86 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_89 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_small_16_exec
#print axioms Mochi.Machine.Mread.span_small_30_exec
#print axioms Mochi.Machine.Mread.span_remaining_26_exec
#print axioms Mochi.Machine.Mread.span_count_65_exec
#print axioms Mochi.Machine.Mread.span_count_86_exec
