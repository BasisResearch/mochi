import MochiMmap.LocateCloseResources
import MochiMmap.PreparedErrorResources

namespace Mochi.Machine.Mmap

/-- Physical errno capture, descriptor close and a selected decoded error footprint. -/
structure StatCleanupRuntimeResources
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc decoderPC stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64) where
  cleanup : LocateCloseRuntimeResources owned d pc stop fd number
  contexts : ∀ e, OpenLoopFrame owned (savedErrnoData d number) e →
    e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → cleanup.live e →
    DecodeErrorRuntimeResources owned large fsBase (decodeErrorArgsData e) caller decoderPC stop rep number path

end Mochi.Machine.Mmap
