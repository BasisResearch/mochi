import MochiMread.TextEscapedRawHeap

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The original opened-table representation and ownership of every actual native read. -/
structure TextAdviceReadResources (owned : BitVec 64 → Prop) (memory : DataMem)
    (base : Int64) (count : Nat) : Prop where
  maps : TextAdviceMaps memory base count
  countOwned : ∀ index, index<8 → owned ((base+2117992).toBitVec+BitVec.ofNat 64 index)
  tableOwned : ∀ entry, entry<count → ∀ index, index<8 →
    owned ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64+BitVec.ofNat 64 index)
  descriptorOwned : ∀ entry, entry<count → ∀ descriptor : UInt64,
    Mem.loadInt memory ((base+2118016).toBitVec+BitVec.ofNat 64 entry*8#64) 8=
      some (descriptor.toNat : Int) → ∀ index, index<16 →
        owned (descriptor.toBitVec+BitVec.ofNat 64 index)

theorem TextAdviceReadResources.frame {owned : BitVec 64 → Prop} {before after : DataMem}
    {base : Int64} {count : Nat} (resources : TextAdviceReadResources owned before base count)
    (frame : ∀ address, owned address → after.get? address=before.get? address) :
    TextAdviceMaps after base count :=
  text_advice_maps_memory_frame owned before after base count resources.maps frame
    resources.countOwned resources.tableOwned resources.descriptorOwned

theorem text_advice_pending_shift (base : Int64) :
    (base+Int64.ofInt (-1568))+2119776=base+2118208 := by
  rw [Int64.add_assoc,show (Int64.ofInt (-1568)+2119776 : Int64)=2118208 by decide]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextAdviceReadResources.frame
#print axioms Mochi.Machine.Mread.text_advice_pending_shift
