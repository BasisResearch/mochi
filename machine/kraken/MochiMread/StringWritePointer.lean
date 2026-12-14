import MochiMread.StringTail
import MochiMmap.Lea

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted LEA computes the exact native output-buffer address. -/
theorem put_string_write_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+88 ≠ stop)
    (resume : runsWith execute stop post fuel
      ⟨{data with regs := {data.regs with rsi := UInt64.ofBitVec (base+2121648).toBitVec}},base+95⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+88⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_string_fetch_88 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+88)+Int64.ofNat 7)+2121553=base+2121648 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simpa only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (88+7 : Int64)=95 by decide] using resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_write_pointer_exec
