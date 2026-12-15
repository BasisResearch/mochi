import MochiMread.TextLatinSetupWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted touched-byte guard selects advice or the continuing program counter. -/
theorem text_latin_counter_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+111≠stop ∧ base+117≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat≤262143 then 186 else 119)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+111⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (text_fill_fetch_111 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (text_fill_fetch_117 _ base code) ?_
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


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_counter_guard_exec
