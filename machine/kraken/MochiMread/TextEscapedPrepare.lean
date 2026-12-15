import MochiMread.TextPackedLatinRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The escaped branch passes the two actual scratch-word addresses to span_of. -/
theorem text_escaped_args_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+384≠stop ∧ base+389≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := data.regs.rsp+8,rsi := data.regs.rsp} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+392⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+384⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_384 _ base code) ?_
  rw [lea64_all]
  simp only [base_address,Reg64s.get64,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,
    show (Int64.ofNat 5 : Int64)=5 by rfl,Int64.add_assoc,show (384+5 : Int64)=389 by rfl]
  refine runsWith_reader_scalar_step text_scalar_executor outside.2 (text_fill_fetch_389 _ base code) ?_
  simp_mmap_at
  apply resume
  all_goals rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_args_exec
