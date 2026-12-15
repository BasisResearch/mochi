import MochiMread.TextTouched
import MochiMread.TextAdviceCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual RIP-relative LEA establishes the native opened-table address. -/
theorem text_latin_advice_lea_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) (outside : base+130≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rbx := (base+2118016).toUInt64} → current.status=data.status →
      runsWith execute stop post fuel ⟨current,base+137⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+130⟩ := by
  refine runsWith_reader_scalar_step executor outside (text_fill_fetch_130 _ base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+130)+Int64.ofNat 7)+2117879=base+2118016 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (130+7 : Int64)=137 by rfl]
  exact resume _ rfl rfl rfl rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_advice_lea_exec
