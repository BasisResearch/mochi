import MochiMmap.CleanupCallResources

namespace Mochi.Machine.Mmap

/-- Native descriptor closure and a selected decoded ENOMEM footprint. -/
structure NoMemoryCleanupRuntimeResources
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc decoderPC stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64) where
  call : CleanupCloseRuntimeResources owned d pc stop
  contexts : ∀ e, OpenLoopFrame owned d e → call.live e →
    DecodeErrorRuntimeResources owned large fsBase (noMemoryArgsData e) caller decoderPC stop rep 12 path

end Mochi.Machine.Mmap
