import MochiMread.TextDiagnosticStringCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_die3_string_write_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorStringWriteInputs owned data base text) :
    Eventually textMachine (ErrorTextWriteResult data initial text)
      ⟨⟨data,base+23⟩,⟨initial,none⟩⟩ := by
  have started := text_die3_string_call_mapped_world owned data base text initial inputs.toErrorStringInputs
    inputs.nonzero (by have short := inputs.short; omega)
  apply eventually_trans textMachine _ _ _ started
  intro ready represented
  have position := represented.1.1
  have sameWorld := represented.1.2.1
  obtain ⟨pending,pendingText,frame,byteInputs⟩ := die3_string_byte_inputs owned data base text initial
    inputs.toErrorStringInputs inputs.codeOwned inputs.byteHelper inputs.byteHelperOwned inputs.short
    inputs.byteReturnNonnegative inputs.byteOutside ready represented
  rcases ready with ⟨⟨current,pc⟩,world⟩
  change pc=base+28 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have codeOwned := inputs.codeOwned
  have second : current.regs.r12=0 := frame.registers.r12.trans inputs.second
  have third : current.regs.rbx=0 := frame.registers.rbx.trans inputs.third
  have completed := text_die3_suffix_write_world owned current base pending initial byteInputs codeOwned
    second third inputs.writeAdmission
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  have savedStatus : current.regs.rbp=data.regs.rbp := frame.registers.rbp
  have original : ErrorWriteResult data initial (pending.push 10) final := by
    simpa only [ErrorWriteResult,die3ExitStatus,savedStatus] using result
  exact (error_text_write_result data initial text pending pendingText final).mp original

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_die3_string_write_world
