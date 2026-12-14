import MochiMread.NumberDigitCompute

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The real digit store changes exactly the previous byte of the incremented pointer. -/
theorem put_number_digit_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+115 ≠ stop)
    (writable : Mem.loadInt data.dmem (data.regs.r8-1).toBitVec 1=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.r8-1).toBitVec 1
        (data.regs.rax.toBitVec.take 8).toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+119⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+115⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_115 data.dmem base code) ?_
  simp_mmap_at
  have address : data.regs.r8.toBitVec+18446744073709551615#64=(data.regs.r8-1).toBitVec := by
    change data.regs.r8.toBitVec+18446744073709551615#64=data.regs.r8.toBitVec-1#64
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (fun value : BitVec 64 => data.regs.r8.toBitVec+value) (by decide)
  rw [address]
  simp only [Reg64s.get_low_W8,Reg64s.get64,MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The actual loop-tail moves, comparison and branch continue exactly for values of at least ten. -/
theorem put_number_digit_tail_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [119,122,125,129] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi,rdi := data.regs.rdx} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdi.toNat < 10 then 131 else 80)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+119⟩ := by
  refine runsWith_reader_scalar_step executor (outside 119 (by decide))
    (put_number_original_fetch_119 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 122 (by decide))
    (put_number_original_fetch_122 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 125 (by decide))
    (put_number_original_fetch_125 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 129 (by decide))
    (put_number_original_fetch_129 data.dmem base code) ?_
  simp_mmap_at
  simp only [bv_sub_zero_nat,UInt64.toNat_toBitVec,show (9#64).toNat=9 by rfl]
  have branch : (9 ≤ data.regs.rdi.toNat ∧ ¬data.regs.rdi.toNat=9) ↔
      ¬data.regs.rdi.toNat < 10 := by omega
  simp only [branch]
  by_cases short : data.regs.rdi.toNat < 10
  · simp only [short,not_true_eq_false,↓reduceIte,Effects.All]
    rw [if_pos short] at resume
    exact resume _ rfl rfl rfl
  · simp only [short,not_false_eq_true,↓reduceIte,Effects.All]
    rw [if_neg short] at resume
    exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_digit_store_exec
#print axioms Mochi.Machine.Mread.put_number_digit_tail_exec
