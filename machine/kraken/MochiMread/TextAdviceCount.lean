import MochiMread.TextTouched
import MochiMread.TextAdviceMapArgs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- RIP-relative address arithmetic for the actual table LEA. -/
theorem text_latin_advice_opened_address (base : Int64) :
    base.toUInt64+130+7+2117879=(base+2118016).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add,Int64.toBitVec_add,Int64.toBitVec_toUInt64,BitVec.add_assoc]
  rfl

/-- The actual XOR and count load establish the first-loop index and empty-table flag. -/
theorem text_latin_advice_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+122≠stop)
    (word : Mem.loadInt data.dmem (base+2117992).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → current.status.zf=(count.toBitVec==0#64) →
      runsWith execute stop post fuel ⟨current,base+130⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+122⟩ := by
  refine runsWith_reader_scalar_step executor outside
    (text_fill_fetch_122 _ base code) ?_
  simp_mmap_at
  have nativeWord : Mem.loadInt data.dmem
      (base.toBitVec+122#64+8#64+2117862#64) 8=some (count.toNat : Int) := by
    simpa only [Int64.toBitVec_add,show (2117992 : Int64).toBitVec=2117992#64 by rfl,
      BitVec.add_assoc,show 122#64+(8#64+2117862#64)=2117992#64 by rfl] using word
  simp only [nativeWord,Effects.All]
  exact resume _ rfl rfl rfl (by simp)


end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_opened_address
#print axioms Mochi.Machine.Mread.text_latin_advice_count_exec
