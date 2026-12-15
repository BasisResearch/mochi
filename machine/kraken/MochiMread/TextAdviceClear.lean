import MochiMread.TextTouched
import MochiMread.TextAdviceMapArgs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native immediate store resets the actual touched-byte counter. -/
theorem text_latin_advice_clear_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+175≠stop)
    (writable : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2117984).toBitVec 8 0 →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+186⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+175⟩ := by
  refine runsWith_reader_scalar_step executor outside (text_fill_fetch_175 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+175#64+11#64+2117798#64=(base+2117984).toBitVec := by
    simp only [Int64.toBitVec_add,show (2117984 : Int64).toBitVec=2117984#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_clear_exec
