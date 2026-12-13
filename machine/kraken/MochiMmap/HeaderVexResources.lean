import MochiMmap.HeaderCopyResources
import MochiMmap.CloseVexResources

namespace Mochi.Machine.Mmap

/-- Physical copy storage and successful native resources after the exact header is installed. -/
structure HeaderVexRuntimeResources
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc classSlot stop : Int64) where
  copy : HeaderCopyRuntimeResources owned false d pc byte
  contexts : ∀ e, HeaderCopyResult owned d byte e →
    CloseVexRuntimeResources
      (fun p => owned p ∨ ∃ i, i < 16 ∧ p=d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size (fun i => byte i.toNat)
      (headerCopyClose false pc) classSlot stop

end Mochi.Machine.Mmap
