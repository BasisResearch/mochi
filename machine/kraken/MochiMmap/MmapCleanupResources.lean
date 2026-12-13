import MochiMmap.LocateCloseResources
import MochiMmap.FreeErrorResources

namespace Mochi.Machine.Mmap

/-- Physical errno capture, close, map release and the selected decoded error. -/
structure MmapCleanupRuntimeResources
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc decoderPC stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64) where
  cleanup : LocateCloseRuntimeResources owned d pc stop fd number
  contexts : ∀ e, OpenLoopFrame owned (savedErrnoData d number) e →
    e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → cleanup.live e →
    FreeErrorRuntimeResources owned large fsBase e caller (pc+15) decoderPC stop rep number path

end Mochi.Machine.Mmap
