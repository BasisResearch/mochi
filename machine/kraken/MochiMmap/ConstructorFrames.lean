import MochiMmap.Rules
import MochiMmap.OpenReturn

namespace Mochi.Machine.Mmap

/-- Preserving the bytes of a window preserves every contained RAM load. -/
theorem loadInt_window_frame (before after : DataMem) (base : BitVec 64)
    (total start width : Nat)
    (hframe : ∀ i, i < total → after.get? (base+BitVec.ofNat 64 i)=
      before.get? (base+BitVec.ofNat 64 i)) (hfit : start+width ≤ total) :
    Mem.loadInt after (base+BitVec.ofNat 64 start) width=
      Mem.loadInt before (base+BitVec.ofNat 64 start) width := by
  apply Mem.loadInt_congr
  intro i hi
  simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hframe (start+i) (by omega)

/-- The existing accessor representation survives later runtime calls and
fresh IO-object stores when its external, native and mapped bytes survive. -/
theorem MapMemory.frame_tail {before after : DataMem} {object map payload size : UInt64}
    {byte : BitVec 64 → UInt8} (h : MapMemory before object map payload size byte)
    (hObject : ∀ i, i < 24 → after.get? (object.toBitVec+BitVec.ofNat 64 i)=
      before.get? (object.toBitVec+BitVec.ofNat 64 i))
    (hNative : ∀ i, i < 32 → after.get? (map.toBitVec+BitVec.ofNat 64 i)=
      before.get? (map.toBitVec+BitVec.ofNat 64 i))
    (hPayload : ∀ i, i < size.toNat → 16 ≤ i → after.get? (payload.toBitVec+BitVec.ofNat 64 i)=
      before.get? (payload.toBitVec+BitVec.ofNat 64 i)) :
    MapMemory after object map payload size byte := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (loadInt_window_frame before after object.toBitVec 24 7 1 hObject (by decide)).trans h.tag
  · exact (loadInt_window_frame before after object.toBitVec 24 16 8 hObject (by decide)).trans h.mapPointer
  · exact (loadInt_window_frame before after map.toBitVec 32 8 8 hNative (by decide)).trans h.sizeWord
  · have hf := loadInt_window_frame before after map.toBitVec 32 0 8 hNative (by decide)
    simp only [BitVec.add_zero] at hf
    exact hf.trans h.payloadPointer
  · intro i hi h16
    have ha : map.toBitVec+i+16#64=map.toBitVec+BitVec.ofNat 64 (i.toNat+16) := by
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
    have hf := loadInt_window_frame before after map.toBitVec 32 (i.toNat+16) 1 hNative (by omega)
    rw [← ha] at hf
    exact hf.trans (h.header i hi h16)
  · intro i hi h16
    have hf : Mem.loadInt after (payload.toBitVec+i) 1=
        Mem.loadInt before (payload.toBitVec+i) 1 := by
      apply Mem.loadInt_congr
      intro j hj
      have hj0 : j=0 := by omega
      subst j
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_zero] using hPayload i.toNat hi h16
    exact hf.trans (h.payloadByte i hi h16)

/-- The existing accessor representation survives later runtime calls and
fresh IO-object stores when its external, native and mapped bytes survive. -/
theorem MapMemory.frame {before after : DataMem} {object map payload size : UInt64}
    {byte : BitVec 64 → UInt8} (h : MapMemory before object map payload size byte)
    (hObject : ∀ i, i < 24 → after.get? (object.toBitVec+BitVec.ofNat 64 i)=
      before.get? (object.toBitVec+BitVec.ofNat 64 i))
    (hNative : ∀ i, i < 32 → after.get? (map.toBitVec+BitVec.ofNat 64 i)=
      before.get? (map.toBitVec+BitVec.ofNat 64 i))
    (hPayload : ∀ i, i < size.toNat → after.get? (payload.toBitVec+BitVec.ofNat 64 i)=
      before.get? (payload.toBitVec+BitVec.ofNat 64 i)) :
    MapMemory after object map payload size byte := by
  exact h.frame_tail hObject hNative (fun i hi _ => hPayload i hi)

end Mochi.Machine.Mmap
