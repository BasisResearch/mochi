import MochiMread.PutSliceZeroLength

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted touched-byte guard selects advice or the continuing program counter. -/
theorem put_slice_counter_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+145≠stop ∧ base+151≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat≤262143 then 235 else 153)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+145⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_zero_scalar_fetch_145 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_zero_scalar_fetch_151 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rax.toBitVec-262143#64=0#64 ↔ data.regs.rax.toNat=262143 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : (data.regs.rax.toNat<262143 ∨ data.regs.rax.toBitVec-262143#64=0#64) ↔
      data.regs.rax.toNat≤262143 := by
    rw [equal]
    omega
  by_cases small : data.regs.rax.toNat≤262143
  all_goals
    simp only [guard,small,↓reduceIte,Effects.All]
    have next := resume
    simp only [small,↓reduceIte] at next
    apply next <;> rfl


/-- Adding the empty slice length changes the real arithmetic flags and retains every data register. -/
theorem put_slice_zero_add_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+135≠stop)
    (empty : data.regs.rcx=0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+138⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+135⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_zero_scalar_fetch_135 _ base code) ?_
  simp_mmap_at
  have zeroAdd (word : UInt64) : 0+word=word := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add,show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.zero_add]
  simp only [empty,zeroAdd]
  apply resume
  · rfl
  · rfl
  · change {data.regs with rcx := 0}=data.regs
    rw [←empty]

end Mochi.Machine.Mread
