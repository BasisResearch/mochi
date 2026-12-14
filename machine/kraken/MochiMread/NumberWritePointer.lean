import MochiMread.NumberOutputTail
import MochiMmap.Lea

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted LEA computes the exact native output-buffer address. -/
theorem put_number_write_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+200 ≠ stop)
    (resume : runsWith execute stop post fuel
      ⟨{data with regs := {data.regs with rsi := UInt64.ofBitVec (base+2121488).toBitVec}},base+207⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+200⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_number_original_fetch_200 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+200)+Int64.ofNat 7)+2121281=base+2121488 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simpa only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (200+7 : Int64)=207 by decide] using resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_write_pointer_exec
