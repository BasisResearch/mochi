import MochiMread.TextAdviceMemoryFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem TextLatinStreamResources.memoryFrame {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {origin : UInt64} {bytes : ByteArray}
    (resources : TextLatinStreamResources owned before base origin bytes)
    (frame : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address) :
    TextLatinStreamResources owned after base origin bytes := by
  refine ⟨bytesAt_frame frame resources.codeOwned resources.code,resources.codeOwned,?_,
    resources.sourceOwned,resources.sourceBound,resources.bufferSeparate,resources.countSeparate,resources.admission⟩
  apply bytesAt_frame frame ?_ resources.source
  intro index inside
  exact resources.sourceOwned index (by simpa only [Mochi.Impl.BA.length_toList] using inside)

theorem TextLatinSlots.memoryFrame {before after : DataMem} {base : Int64}
    (slots : TextLatinSlots before base)
    (frame : ∀ index, index<65536 → after.get? ((base+2118240).toBitVec+BitVec.ofNat 64 index)=
      before.get? ((base+2118240).toBitVec+BitVec.ofNat 64 index)) :
    TextLatinSlots after base := by
  intro index inside
  obtain ⟨old,readable⟩ := slots index inside
  refine ⟨old,?_⟩
  have kept : Mem.loadInt after ((base+2118240).toBitVec+BitVec.ofNat 64 index) 1=
      Mem.loadInt before ((base+2118240).toBitVec+BitVec.ofNat 64 index) 1 := by
    apply Mem.loadInt_congr
    intro offset small
    have zero : offset=0 := by omega
    subst offset
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using frame index inside
  exact kept.trans readable

theorem text_latin_pending_memory_frame {before after : DataMem} {base : Int64} {pending : ByteArray}
    (pendingAt : BytesAt before (base+2118240).toBitVec pending.toList) (bound : pending.size≤65536)
    (frame : ∀ index, index<65536 → after.get? ((base+2118240).toBitVec+BitVec.ofNat 64 index)=
      before.get? ((base+2118240).toBitVec+BitVec.ofNat 64 index)) :
    BytesAt after (base+2118240).toBitVec pending.toList := by
  intro index inside
  have small : index<65536 := by
    have length : index<pending.size := by simpa only [Mochi.Impl.BA.length_toList] using inside
    omega
  exact (frame index small).trans (pendingAt index inside)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.TextLatinStreamResources.memoryFrame
#print axioms Mochi.Machine.Mread.TextLatinSlots.memoryFrame
#print axioms Mochi.Machine.Mread.text_latin_pending_memory_frame
