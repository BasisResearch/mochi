import MochiMmap.PairWords
import MochiMmap.HeaderLayout
import MochiMmap.StoreWord
import MochiMmap.Stack

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def externalObjectHeader : UInt64 := 0xfe00001800000001

def externalObjectMemory (mem : DataMem) (object classPointer mapPointer : UInt64) : DataMem :=
  Mem.storeInt (Mem.storeInt mem object.toBitVec 8 externalObjectHeader.toBitVec.toInt)
    (object.toBitVec+8#64) 16 (mapPointer.toBitVec ++ classPointer.toBitVec).toInt

theorem external_object_header_bytes :
    Int.toBytes 8 externalObjectHeader.toBitVec.toInt=[1,0,0,0,24,0,0,254] := by decide

/-- The exact 24-byte external object has reference count one, tag 254,
its class pointer and its native map pointer in the runtime's fields. -/
theorem external_object_fields (mem : DataMem) (object classPointer mapPointer : UInt64) :
    let after := externalObjectMemory mem object classPointer mapPointer
    Mem.loadInt after object.toBitVec 8=some (externalObjectHeader.toNat : Int) ∧
    Mem.loadInt after (object.toBitVec+8#64) 8=some (classPointer.toNat : Int) ∧
    Mem.loadInt after (object.toBitVec+16#64) 8=some (mapPointer.toNat : Int) ∧
    Mem.loadInt after (object.toBitVec+7#64) 1=some 254 := by
  let counted := Mem.storeInt mem object.toBitVec 8 externalObjectHeader.toBitVec.toInt
  have hHead := load_store_offsets_disjoint counted object.toBitVec 8 0 16 8
    (mapPointer.toBitVec ++ classPointer.toBitVec).toInt (by decide) (by decide) (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hHead
  have hTag := load_store_offsets_disjoint counted object.toBitVec 8 7 16 1
    (mapPointer.toBitVec ++ classPointer.toBitVec).toInt (by decide) (by decide) (by decide)
  have hTagStored : Mem.loadInt counted (object.toBitVec+7#64) 1=some 254 := by
    have h := stored_byte mem object.toBitVec 8 7 externalObjectHeader.toBitVec.toInt (by decide) (by decide)
    have hb : counted[object.toBitVec+7#64]?=some 254 := by
      simpa only [counted,Std.ExtHashMap.get?_eq_getElem?,external_object_header_bytes,
        show ([1,0,0,0,24,0,0,254] : List UInt8)[7]?=some 254 by decide] using h
    simp [Mem.loadInt,Mem.loadBytes,List.allSome,Int.ofBytes,hb]
  refine ⟨hHead.trans (load_stored_u64 mem object.toBitVec externalObjectHeader.toBitVec),
    pair_store_low counted (object.toBitVec+8#64) mapPointer.toBitVec classPointer.toBitVec,?_,
    hTag.trans hTagStored⟩
  have h := pair_store_high counted (object.toBitVec+8#64) mapPointer.toBitVec classPointer.toBitVec
  change Mem.loadInt (Mem.storeInt counted (object.toBitVec+8#64) 16
    (mapPointer.toBitVec ++ classPointer.toBitVec).toInt) (object.toBitVec+8#64+8#64) 8=
      some (mapPointer.toNat : Int) at h
  change Mem.loadInt (Mem.storeInt counted (object.toBitVec+8#64) 16
    (mapPointer.toBitVec ++ classPointer.toBitVec).toInt) (object.toBitVec+16#64) 8=
      some (mapPointer.toNat : Int)
  simpa only [BitVec.add_assoc,show (8#64)+(8#64)=16#64 by decide,
    Option.bind_some,Option.pure_def] using h

/-- Both emitted object stores retain every selected byte outside the new
allocation, including the represented native mapping and copied header. -/
theorem external_object_memory_frame (owned : BitVec 64 → Prop) (mem : DataMem)
    (object classPointer mapPointer : UInt64)
    (hSeparate : ∀ p, owned p → ∀ i, i < 24 → p ≠ object.toBitVec+BitVec.ofNat 64 i) :
    ∀ p, owned p → (externalObjectMemory mem object classPointer mapPointer).get? p=mem.get? p := by
  intro p hp
  apply Eq.trans (Mem.get?_storeInt_of_ne _ (object.toBitVec+8#64) p 16 _ ?_)
  · exact Mem.get?_storeInt_of_ne mem object.toBitVec p 8 _
      (fun i hi => hSeparate p hp i (by omega))
  · intro i hi
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hSeparate p hp (8+i) (by omega)

/-- Installing the external-object fields establishes the existing accessor
representation while retaining the supplied native mapping and saved bytes. -/
theorem external_object_mapMemory (mem : DataMem)
    (object classPointer map payload size : UInt64) (byte : BitVec 64 → UInt8)
    (hSize : Mem.loadInt mem (map.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt mem map.toBitVec 8=some (payload.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt mem (map.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt mem (payload.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeApart : ∀ i, i < 32 → ∀ j, j < 24 →
      map.toBitVec+BitVec.ofNat 64 i ≠ object.toBitVec+BitVec.ofNat 64 j)
    (hPayloadApart : ∀ i, i < size.toNat → ∀ j, j < 24 →
      payload.toBitVec+BitVec.ofNat 64 i ≠ object.toBitVec+BitVec.ofNat 64 j) :
    MapMemory (externalObjectMemory mem object classPointer map) object map payload size byte := by
  let owned := fun p : BitVec 64 =>
    (∃ i, i < 32 ∧ p=map.toBitVec+BitVec.ofNat 64 i) ∨
    (∃ i, i < size.toNat ∧ p=payload.toBitVec+BitVec.ofNat 64 i)
  have hSeparate : ∀ p, owned p → ∀ j, j < 24 →
      p ≠ object.toBitVec+BitVec.ofNat 64 j := by
    intro p hp j hj
    rcases hp with ⟨i,hi,hp⟩ | ⟨i,hi,hp⟩
    · subst p
      exact hNativeApart i hi j hj
    · subst p
      exact hPayloadApart i hi j hj
  have hFrame := external_object_memory_frame owned mem object classPointer map hSeparate
  have hNative (offset count : Nat) (hn : offset+count ≤ 32) :
      Mem.loadInt (externalObjectMemory mem object classPointer map)
        (map.toBitVec+BitVec.ofNat 64 offset) count=
      Mem.loadInt mem (map.toBitVec+BitVec.ofNat 64 offset) count := by
    apply loadInt_frame _ _ hFrame
    intro i hi
    refine Or.inl ⟨offset+i,by omega,?_⟩
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨_,_,hMap,hTag⟩ := external_object_fields mem object classPointer map
  refine ⟨hTag,hMap,?_,?_,?_,?_⟩
  · exact (hNative 8 8 (by decide)).trans hSize
  · have hp : Mem.loadInt (externalObjectMemory mem object classPointer map) map.toBitVec 8=
        Mem.loadInt mem map.toBitVec 8 := by
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hNative 0 8 (by decide)
    exact hp.trans hPointer
  · intro i hi h16
    have h := (hNative (i.toNat+16) 1 (by omega))
    have ha : map.toBitVec+BitVec.ofNat 64 (i.toNat+16)=map.toBitVec+i+16#64 := by
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rw [BitVec.add_assoc]
    rw [ha] at h
    exact h.trans (hHeader i hi h16)
  · intro i hi h16
    apply Eq.trans (loadInt_frame (payload.toBitVec+i) 1 hFrame ?_) (hPayload i hi h16)
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    refine Or.inr ⟨i.toNat,hi,?_⟩
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Mochi.Machine.Mmap
