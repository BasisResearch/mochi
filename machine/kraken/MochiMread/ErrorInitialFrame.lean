import MochiMread.ErrorDamagedEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The initial resource predicate depends on the original RAM and register words. -/
theorem ErrorInitialFixedInputs.congr (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8)
    (inputs : ErrorInitialFixedInputs owned data base payload text)
    (memory : current.dmem=data.dmem) (registers : current.regs=data.regs) :
    ErrorInitialFixedInputs owned current base payload text := by
  exact {
    physical := {
      flush := {
        code := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.code
        helper := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.helper
        payloadRead := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.payloadRead
        limit := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.limit
        helperOwned := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.helperOwned
        payloadOwned := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.payloadOwned
        countWord := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.countWord
        slot := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.slot
        callSeparate := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.callSeparate
        countDisjoint := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.countDisjoint
        countStackDisjoint := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.countStackDisjoint
        returnNonnegative := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.returnNonnegative
        outside := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.outside
        admission := by
          simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.flush.admission
      }
      codeOwned := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.codeOwned
      stringHelper := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.stringHelper
      stringHelperOwned := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.stringHelperOwned
      source := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.source
      sourceOwned := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.sourceOwned
      mapped := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.mapped
      bufferDisjoint := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.bufferDisjoint
      stringReturnNonnegative := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.stringReturnNonnegative
      stringOutside := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.stringOutside
      stringAdmission := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.stringAdmission
      byteHelper := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.byteHelper
      byteHelperOwned := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.byteHelperOwned
      nonzero := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.nonzero
      short := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.short
      second := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.second
      third := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.third
      byteReturnNonnegative := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.byteReturnNonnegative
      byteOutside := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.byteOutside
      writeAdmission := by
        simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.physical.writeAdmission
    }
    separate := by
      simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.separate
    countSeparate := by
      simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.countSeparate
    slots := by
      simpa only [die3PrologueData,nearCallData,eqCallData,memory,registers] using inputs.slots
  }

end Mochi.Machine.Mread
