import MochiMmap.CleanupCallResources

namespace Mochi.Machine.Mmap

/-- Native map release and a selected decoded errno footprint after release. -/
structure FreeErrorRuntimeResources
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc decoderPC stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64) where
  call : CleanupFreeRuntimeResources owned d pc stop
  contexts : ∀ t, OpenLoopFrame owned d t.data → call.freed d.regs.r13 t →
    DecodeErrorRuntimeResources owned large fsBase (decodeErrorArgsData t.data) caller decoderPC stop rep number path

end Mochi.Machine.Mmap
