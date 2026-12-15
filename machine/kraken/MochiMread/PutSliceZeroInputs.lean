import MochiMread.PutSliceZeroPrologue

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall

/-- Original code, counter and exactly four save slots for an admitted empty native slice. -/
structure PutSliceZeroInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutSliceBytes
  codeOwned : ∀ i, i<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 i)
  counterOwned : ∀ i, i<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 i)
  stackOwned : ∀ i, i<8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24,32] →
    ∀ i, i<8 → p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i
  slots : PutSliceStackWords data 4
  returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt
  counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int)
  counterBound : counter.toNat≤262143
  empty : data.regs.rcx=0
  offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat
  outside : ∀ pc : Nat, pc<837 → base+Int64.ofNat pc≠stop

end Mochi.Machine.Mread
