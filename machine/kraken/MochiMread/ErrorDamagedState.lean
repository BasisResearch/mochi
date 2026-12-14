import MochiMread.ErrorInitialFixed

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Exact argument moves and real pushed return words in the damaged and die wrappers. -/
def damagedDie3Data (data : MachineData) (base : Int64) : MachineData :=
  let arguments := {data with regs := {data.regs with
    rdx := 4,rsi := 0,rdi := UInt64.ofBitVec (base+14992).toBitVec}}
  let first := nearCallData arguments (base+19)
  let forwarded := {first with regs := {first.regs with
    rcx := UInt64.ofBitVec ((first.regs.rdx.toBitVec.take 32).zeroExtend 64),rdx := 0}}
  nearCallData forwarded ((base+Int64.ofInt (-16))+9)

/-- The actual wrappers supply the fixed source, null optional pointers and requested status4. -/
theorem damaged_die3_arguments (data : MachineData) (base : Int64) :
    (damagedDie3Data data base).regs=
      {data.regs with
        rsp := data.regs.rsp-8-8
        rdi := UInt64.ofBitVec (base+14992).toBitVec,rsi := 0,rdx := 0,rcx := 4} := by
  rfl

/-- The wrappers retain the original vector file. -/
theorem damaged_die3_vectors (data : MachineData) (base : Int64) :
    (damagedDie3Data data base).zmms=data.zmms := rfl

end Mochi.Machine.Mread
