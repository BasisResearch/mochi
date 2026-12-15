import MochiMread.TextTouched
import MochiMread.TextAdviceBegin

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The actual CMP and JB select another descriptor precisely when the cursor is below the count. -/
theorem text_latin_advice_loop_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+166≠stop ∧ base+173≠stop)
    (word : Mem.loadInt data.dmem (base+2117992).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r8.toNat<count.toNat then 144 else 175)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+166⟩ := by
  refine runsWith_reader_scalar_step executor outside.1
    (text_fill_fetch_166 _ base code) ?_
  simp_mmap_at
  have nativeWord : Mem.loadInt data.dmem
      (base.toBitVec+166#64+7#64+2117819#64) 8=some (count.toNat : Int) := by
    simpa only [Int64.toBitVec_add,show (2117992 : Int64).toBitVec=2117992#64 by rfl,
      BitVec.add_assoc,show 166#64+(7#64+2117819#64)=2117992#64 by rfl] using word
  simp only [nativeWord,Effects.All]
  refine runsWith_reader_scalar_step executor outside.2
    (text_fill_fetch_173 _ base code) ?_
  simp_mmap_at
  have countModulo : (count.toNat : Int)%(18446744073709551616 : Int)=(count.toNat : Int) := by
    apply Int.emod_eq_of_lt
    · omega
    · have bound := count.toNat_lt
      omega
  have nativeGuard : ((data.regs.r8.toNat : Int)<(count.toNat : Int)%(18446744073709551616 : Int)) ↔
      data.regs.r8.toNat<count.toNat := by
    rw [countModulo]
    omega
  simp only [nativeGuard]
  by_cases active : data.regs.r8.toNat<count.toNat
  all_goals
    simp only [active,↓reduceIte,Effects.All,show (173+2 : Int64)=175 by rfl]
    have next := resume
    simp only [active,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_loop_guard_exec
