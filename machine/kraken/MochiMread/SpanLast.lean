import MochiMread.SpanOffsets

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual size guard selects its damaged or continuing program counter. -/
theorem span_small_124_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+124≠stop ∧ base+128≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat≤7 then 176 else 130)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+124⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_124 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_128 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rax.toBitVec-7#64=0#64 ↔ data.regs.rax.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : (data.regs.rax.toNat<7 ∨ data.regs.rax.toBitVec-7#64=0#64) ↔
      data.regs.rax.toNat≤7 := by
    rw [equal]
    omega
  by_cases small : data.regs.rax.toNat≤7
  all_goals
    simp only [guard,small,↓reduceIte,Effects.All]
    have next := resume
    simp only [small,↓reduceIte] at next
    apply next <;> rfl

/-- The index-only LEA computes the second word's actual native address. -/
theorem span_last_scaled_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := none,idx := some ⟨.rdx,.W64⟩,disp := .int64 24} registers position)=
      registers.rdx.toBitVec*8#64+24#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

/-- The actual second-cell LEA and capacity check select the native load or zero path. -/
theorem span_last_offset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [130,138,142,145] → base+Int64.ofNat pc≠stop)
    (long : 8≤data.regs.rax.toNat)
    (computed : offset=UInt64.ofBitVec (data.regs.rdx.toBitVec*8#64+24#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := offset,rax := data.regs.rax-8} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat-8<offset.toNat then 176 else 147)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+130⟩ := by
  refine runsWith_reader_scalar_step executor (outside 130 (by decide)) (span_fetch_130 _ base code) ?_
  simp_mmap_at
  simp only [span_last_scaled_address]
  rw [←computed]
  refine runsWith_reader_scalar_step executor (outside 138 (by decide)) (span_fetch_138 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 142 (by decide)) (span_fetch_142 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 145 (by decide)) (span_fetch_145 _ base code) ?_
  simp_mmap_at
  have modular : (18446744073709551608+data.regs.rax.toNat)%18446744073709551616=
      data.regs.rax.toNat-8 := by
    have bound := data.regs.rax.toNat_lt
    omega
  simp only [modular]
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_small_124_exec
#print axioms Mochi.Machine.Mread.span_last_scaled_address
#print axioms Mochi.Machine.Mread.span_last_offset_exec
