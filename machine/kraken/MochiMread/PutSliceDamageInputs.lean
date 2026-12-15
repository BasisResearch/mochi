import MochiMread.PutSliceDamageCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall

/-- The damaged entry stack depth after four saves and the actual diagnostic CALL. -/
def putSliceDamageProjection (data : MachineData) : MachineData :=
  {data with regs := {data.regs with rsp := data.regs.rsp-8-8-8-8-8}}

/-- Original RAM, five stack slots and full diagnostic resources for either rejected slice guard. -/
structure PutSliceDamageInputs (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutSliceBytes
  codeOwned : ∀ i, i<readerPutSliceBytes.length → retained (base.toBitVec+BitVec.ofNat 64 i)
  slots : PutSliceStackWords data 5
  invalid : data.regs.rsi.toNat<data.regs.rcx.toNat ∨
    data.regs.rsi.toNat-data.regs.rcx.toNat<data.regs.rdx.toNat
  handler : DamagedInitialResources owned (putSliceDamageProjection data) (base-1104) pending
  handlerOwned : ∀ p, DamagedInitialRead owned (putSliceDamageProjection data) (base-1104) p → retained p
  separate : ∀ p, retained p → ∀ offset : Nat, offset ∈ [8,16,24,32,40] →
    ∀ i, i<8 → p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i

end Mochi.Machine.Mread
