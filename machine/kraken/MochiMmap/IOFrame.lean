import MochiMmap.IOSuccess

namespace Mochi.Machine.Mmap

/-- Selected original memory may precede the successful allocation suffix. -/
theorem MappedIOObjectReturn.memory_frame {owned : BitVec 64 → Prop}
    {before original : DataMem} {caller : MachineData}
    {object classPointer map mapped size : UInt64} {byte : BitVec 64 → UInt8}
    {t : MachineState}
    (h : MappedIOObjectReturn owned before caller object classPointer map mapped size byte t)
    (hMemory : ∀ p, owned p → before.get? p=original.get? p) :
    MappedIOObjectReturn owned original caller object classPointer map mapped size byte t := by
  exact ⟨h.io.memory_frame hMemory,h.objectNonnull,h.objectHeader,h.objectClass,h.mapping⟩


/-- The original selected caller frame projects from a larger live footprint. -/
theorem MappedIOObjectReturn.mono {small large : BitVec 64 → Prop}
    {before : DataMem} {caller : MachineData}
    {object classPointer map mapped size : UInt64} {byte : BitVec 64 → UInt8}
    {t : MachineState}
    (h : MappedIOObjectReturn large before caller object classPointer map mapped size byte t)
    (hSubset : ∀ p, small p → large p) :
    MappedIOObjectReturn small before caller object classPointer map mapped size byte t := by
  exact ⟨h.io.mono hSubset,h.objectNonnull,h.objectHeader,h.objectClass,h.mapping⟩


end Mochi.Machine.Mmap
