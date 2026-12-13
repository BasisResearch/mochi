import MochiMmap.ObjectAllocReady
import MochiMmap.ConstructorStoreBridge
import MochiMmap.ConstructorFrames
import MochiMmap.OpenLoopFrame

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- External-object publication needs separation from the copied native
header and the mapped tail used by accessors. -/
theorem external_object_mapMemory_tail (mem : DataMem)
    (object classPointer map payload size : UInt64) (byte : BitVec 64 → UInt8)
    (hSize : Mem.loadInt mem (map.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt mem map.toBitVec 8=some (payload.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt mem (map.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt mem (payload.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeApart : ∀ i, i < 32 → ∀ j, j < 24 →
      map.toBitVec+BitVec.ofNat 64 i ≠ object.toBitVec+BitVec.ofNat 64 j)
    (hPayloadApart : ∀ i, i < size.toNat → 16 ≤ i → ∀ j, j < 24 →
      payload.toBitVec+BitVec.ofNat 64 i ≠ object.toBitVec+BitVec.ofNat 64 j) :
    MapMemory (externalObjectMemory mem object classPointer map) object map payload size byte := by
  let owned := fun p : BitVec 64 =>
    (∃ i, i < 32 ∧ p=map.toBitVec+BitVec.ofNat 64 i) ∨
    (∃ i, i < size.toNat ∧ 16 ≤ i ∧ p=payload.toBitVec+BitVec.ofNat 64 i)
  have hSeparate : ∀ p, owned p → ∀ j, j < 24 →
      p ≠ object.toBitVec+BitVec.ofNat 64 j := by
    intro p hp j hj
    rcases hp with ⟨i,hi,hp⟩ | ⟨i,hi,h16,hp⟩
    · subst p
      exact hNativeApart i hi j hj
    · subst p
      exact hPayloadApart i hi h16 j hj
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
    refine Or.inr ⟨i.toNat,hi,h16,?_⟩
    simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- A freshly allocated external object carries the saved-header mapping,
complete object/class words and the retained constructor caller resources. -/
structure ExternalMapResult (owned : BitVec 64 → Prop) (before : MachineData)
    (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8) (after : MachineData) : Prop where
  frame : OpenLoopFrame owned before after
  nonnull : after.regs.rbx ≠ 0
  header : Mem.loadInt after.dmem after.regs.rbx.toBitVec 8=some (externalObjectHeader.toNat : Int)
  klass : Mem.loadInt after.dmem (after.regs.rbx.toBitVec+8#64) 8=some (classPointer.toNat : Int)
  mapping : MapMemory after.dmem after.regs.rbx map mapped size byte



/-- A wrapped external object retains a readable next CALL slot and the
allocator's separation of its fresh heap block from that stack word. -/
structure ExternalMapResources (owned : BitVec 64 → Prop) (before : MachineData)
    (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8) (after : MachineData) : Prop
    extends ExternalMapResult owned before classPointer map mapped size byte after where
  callSlot : ∃ word : Int, Mem.loadInt after.dmem (after.regs.rsp.toBitVec-8#64) 8=some word
  objectCallSeparate : ∀ i, i < 8 → ∀ j, j < 24 →
    after.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i ≠ after.regs.rbx.toBitVec+BitVec.ofNat 64 j

/-- The exact three external-object stores preserve the allocator's ordinary
next return-stack word because the fresh object is separate from it. -/
theorem external_map_resources_of_memory (owned : BitVec 64 → Prop)
    (before snapshot after : MachineData) (classPointer map mapped size writeClass writeMap : UInt64)
    (byte : BitVec 64 → UInt8)
    (hResult : ExternalMapResult owned before classPointer map mapped size byte after)
    (hMemory : after.dmem=externalObjectMemory snapshot.dmem snapshot.regs.rbx writeClass writeMap)
    (hStack : after.regs.rsp=snapshot.regs.rsp) (hObject : after.regs.rbx=snapshot.regs.rbx)
    (hSlot : ∃ word : Int, Mem.loadInt snapshot.dmem (snapshot.regs.rsp.toBitVec-8#64) 8=some word)
    (hApart : ∀ i, i < 8 → ∀ j, j < 24 →
      snapshot.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i ≠ snapshot.regs.rbx.toBitVec+BitVec.ofNat 64 j) :
    ExternalMapResources owned before classPointer map mapped size byte after := by
  let scratchOwned := fun p : BitVec 64 =>
    ∃ i, i < 8 ∧ p=snapshot.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  have hSeparate : ∀ p, scratchOwned p → ∀ j, j < 24 →
      p ≠ snapshot.regs.rbx.toBitVec+BitVec.ofNat 64 j := by
    intro p hp j hj
    obtain ⟨i,hi,hp⟩ := hp
    subst p
    exact hApart i hi j hj
  have hMemoryFrame := external_object_memory_frame scratchOwned snapshot.dmem snapshot.regs.rbx
    writeClass writeMap hSeparate
  constructor
  · exact hResult
  · obtain ⟨word,hword⟩ := hSlot
    refine ⟨word,?_⟩
    rw [hStack,hMemory]
    exact (loadInt_frame _ 8 hMemoryFrame (fun i hi => ⟨i,hi,rfl⟩)).trans hword
  · simpa only [hStack,hObject] using hApart

/-- Selected ownership can grow to include the new external object's whole
header and pair while staying separate from the next pushed CALL word. -/
theorem ExternalMapResources.call_separate (owned : BitVec 64 → Prop)
    (before after : MachineData) (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (h : ExternalMapResources owned before classPointer map mapped size byte after)
    (hOld : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ before.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    ∀ p, (owned p ∨ ∃ j, j < 24 ∧ p=after.regs.rbx.toBitVec+BitVec.ofNat 64 j) →
      ∀ i, i < 8 → p ≠ after.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
  intro p hp i hi
  rcases hp with hp | ⟨j,hj,hp⟩
  · rw [h.frame.stack]
    exact hOld p hp i hi
  · subst p
    exact Ne.symm (h.objectCallSeparate i hi j hj)


/-- Complete VEX wrapping also retains the next ordinary CALL resources. -/
theorem external_vex_alloc_wrap_resources_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false))
    (hGuardOwned : ∀ i, i < (externalAllocGuardBytes false).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
      BytesAt e.dmem (pc+22).toBitVec externalVexWrapBytes →
      execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩)
    (hcWrap : BytesAt d.dmem (pc+22).toBitVec externalVexWrapBytes)
    (hWrapOwned : ∀ i, i < 29 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i))
    (hsWrap : ∀ off : Nat, off ∈ [0,10,15,18,24] → (pc+22)+.ofNat off ≠ stop)
    (hClass : d.regs.rbp=classPointer)
    (hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (cont : ∀ e : MachineData, ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      runsWith execute stop post fuel ⟨e,pc+51⟩) :
    runsWith execute stop post (fuel+11) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+5)+6) ⟨d,pc⟩
  apply external_alloc_ready_loaded execute owned false fsBase available runtime d pc entry stop
    a b c z oldCallSlot (fuel+5) post hargs hcall hruntime hguard hcArgs hcCall hcGuard
    hGuardOwned hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract
  intro t hpc halloc af oldHead oldPair next hFrame hHead hPair hSeparate
  have hAbi := ByteReturn.nearLoopFrame owned (objectAllocArgsData true d) (pc+5+5) _ t
    ⟨rfl,halloc.memory,halloc.stack,halloc.rbx,halloc.rbp,halloc.r12,halloc.r13,halloc.r14,halloc.r15⟩
    hStackSeparate
  have hsp : next.regs.rsp=d.regs.rsp := hAbi.stack
  have h13 : next.regs.r13=d.regs.r13 := halloc.r13
  have hc : BytesAt next.dmem (pc+22).toBitVec externalVexWrapBytes :=
    bytesAt_frame hFrame (by simpa [externalVexWrapBytes,externalHeaderValueBytes,vectorMovqBytes,
      externalHeaderStoreBytes,constructorInsertBytes,externalVexStoreBytes,
      constructorLoadBytes,externalMapMoveBytes,externalUnpackBytes,externalLegacyStoreBytes] using hWrapOwned) hcWrap
  have hn (offset width : Nat) (hfit : offset+width ≤ 32) :
      Mem.loadInt next.dmem (d.regs.r13.toBitVec+BitVec.ofNat 64 offset) width=
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+BitVec.ofNat 64 offset) width :=
    loadInt_window_frame d.dmem next.dmem d.regs.r13.toBitVec 32 offset width
      (fun i hi => hFrame _ (hNativeOwned i hi)) hfit
  have hSizeNext : Mem.loadInt next.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int) :=
    (hn 8 8 (by decide)).trans hSize
  have hPointerNext : Mem.loadInt next.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int) := by
    have hf := hn 0 8 (by decide)
    simp only [BitVec.add_zero] at hf
    exact hf.trans hPointer
  have hHeaderNext (i : BitVec 64) (hi : i.toNat < size.toNat) (h16 : i.toNat < 16) :
      Mem.loadInt next.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int) := by
    have hf := hn (i.toNat+16) 1 (by omega)
    have ha : d.regs.r13.toBitVec+BitVec.ofNat 64 (i.toNat+16)=d.regs.r13.toBitVec+i+16#64 := by
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
    rw [ha] at hf
    exact hf.trans (hHeader i hi h16)
  have hPayloadNext (i : BitVec 64) (hi : i.toNat < size.toNat) (h16 : 16 ≤ i.toNat) :
      Mem.loadInt next.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int) := by
    apply Eq.trans (loadInt_frame _ 1 hFrame ?_) (hPayload i hi h16)
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simpa only [BitVec.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] using hPayloadOwned i.toNat hi h16
  have hNativeApart : ∀ i, i < 32 → ∀ j, j < 24 →
      d.regs.r13.toBitVec+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j :=
    fun i hi j hj => hSeparate _ (hNativeOwned i hi) j hj
  have hPayloadApart : ∀ i, i < size.toNat → 16 ≤ i → ∀ j, j < 24 →
      mapped.toBitVec+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j :=
    fun i hi h16 j hj => hSeparate _ (hPayloadOwned i hi h16) j hj
  have hClassNext : next.regs.rbp=classPointer := halloc.rbp.trans hClass
  have hwrapRun := external_vex_wrap_store_loaded execute owned fsBase next (pc+22) stop
    oldHead oldPair fuel post hwrap hc hWrapOwned hSeparate hsWrap hHead hPair
  rw [show (pc+5+5)+12=pc+22 by simp only [Int64.add_assoc]; rfl]
  apply hwrapRun
  intro hWrapFrame
  have hFinalFrame : OpenLoopFrame owned d (externalVexWrapData next) :=
    ⟨fun p hp => (hWrapFrame p hp).trans (hFrame p hp),hAbi.stack,hAbi.path,
      hAbi.r12,hAbi.r13,hAbi.r14,hAbi.r15⟩
  have hMap : MapMemory (externalVexWrapData next).dmem next.regs.rbx d.regs.r13 mapped size byte := by
    change MapMemory (externalObjectMemory next.dmem next.regs.rbx next.regs.rbp next.regs.r13)
      next.regs.rbx d.regs.r13 mapped size byte
    rw [h13]
    exact external_object_mapMemory_tail next.dmem next.regs.rbx next.regs.rbp d.regs.r13 mapped size byte
      hSizeNext hPointerNext hHeaderNext hPayloadNext hNativeApart hPayloadApart
  have hFields := external_object_fields next.dmem next.regs.rbx next.regs.rbp next.regs.r13
  have hResult : ExternalMapResult owned d classPointer d.regs.r13 mapped size byte (externalVexWrapData next) := by
    constructor
    · exact hFinalFrame
    · change t.data.regs.rax ≠ 0
      exact halloc.nonnull
    · change Mem.loadInt (externalObjectMemory next.dmem next.regs.rbx next.regs.rbp next.regs.r13)
        next.regs.rbx.toBitVec 8=some (externalObjectHeader.toNat : Int)
      exact hFields.1
    · change Mem.loadInt (externalObjectMemory next.dmem next.regs.rbx next.regs.rbp next.regs.r13)
        (next.regs.rbx.toBitVec+8#64) 8=some (classPointer.toNat : Int)
      simpa only [hClassNext] using hFields.2.1
    · change MapMemory (externalVexWrapData next).dmem next.regs.rbx d.regs.r13 mapped size byte
      exact hMap
  have hCallApart : ∀ i, i < 8 → ∀ j, j < 24 →
      next.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j := by
    intro i hi j hj
    exact halloc.heapCallSeparate i hi j hj
  have hResources : ExternalMapResources owned d classPointer d.regs.r13 mapped size byte (externalVexWrapData next) :=
    external_map_resources_of_memory owned d next (externalVexWrapData next) classPointer d.regs.r13 mapped size
      next.regs.rbp next.regs.r13 byte hResult rfl rfl rfl halloc.callSlot hCallApart
  simpa only [Int64.add_assoc,show (22+29 : Int64)=51 by decide] using cont (externalVexWrapData next) hResources

theorem external_vex_alloc_wrap_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false))
    (hGuardOwned : ∀ i, i < (externalAllocGuardBytes false).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
      BytesAt e.dmem (pc+22).toBitVec externalVexWrapBytes →
      execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩)
    (hcWrap : BytesAt d.dmem (pc+22).toBitVec externalVexWrapBytes)
    (hWrapOwned : ∀ i, i < 29 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i))
    (hsWrap : ∀ off : Nat, off ∈ [0,10,15,18,24] → (pc+22)+.ofNat off ≠ stop)
    (hClass : d.regs.rbp=classPointer)
    (hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (cont : ∀ e : MachineData, ExternalMapResult owned d classPointer d.regs.r13 mapped size byte e →
      runsWith execute stop post fuel ⟨e,pc+51⟩) :
    runsWith execute stop post (fuel+11) ⟨d,pc⟩ := by
  exact external_vex_alloc_wrap_resources_loaded
    execute owned fsBase available runtime d classPointer mapped size byte pc entry stop a b c z
    oldCallSlot fuel post hargs hcall hruntime hguard hcArgs hcCall hcGuard hGuardOwned
    hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract hwrap hcWrap
    hWrapOwned hsWrap hClass hSize hPointer hHeader hPayload hNativeOwned hPayloadOwned
    (fun e hr => cont e hr.toExternalMapResult)


/-- Complete legacy wrapping also retains the next ordinary CALL resources. -/
theorem external_legacy_alloc_wrap_resources_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true))
    (hGuardOwned : ∀ i, i < (externalAllocGuardBytes true).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
      BytesAt e.dmem (pc+22).toBitVec externalLegacyWrapBytes →
      execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩)
    (hcWrap : BytesAt d.dmem (pc+22).toBitVec externalLegacyWrapBytes)
    (hWrapOwned : ∀ i, i < 32 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i))
    (hsWrap : ∀ off : Nat, off ∈ [0,6,11,21,24,28] → (pc+22)+.ofNat off ≠ stop)
    (hClass : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int))
    (hClassOwned : ∀ i, i < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i))
    (hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (cont : ∀ e : MachineData, ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      runsWith execute stop post fuel ⟨e,pc+54⟩) :
    runsWith execute stop post (fuel+12) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+6)+6) ⟨d,pc⟩
  apply external_alloc_ready_loaded execute owned true fsBase available runtime d pc entry stop
    a b c z oldCallSlot (fuel+6) post hargs hcall hruntime hguard hcArgs hcCall hcGuard
    hGuardOwned hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract
  intro t hpc halloc af oldHead oldPair next hFrame hHead hPair hSeparate
  have hAbi := ByteReturn.nearLoopFrame owned (objectAllocArgsData true d) (pc+5+5) _ t
    ⟨rfl,halloc.memory,halloc.stack,halloc.rbx,halloc.rbp,halloc.r12,halloc.r13,halloc.r14,halloc.r15⟩
    hStackSeparate
  have hsp : next.regs.rsp=d.regs.rsp := hAbi.stack
  have h13 : next.regs.r13=d.regs.r13 := halloc.r13
  have hc : BytesAt next.dmem (pc+22).toBitVec externalLegacyWrapBytes :=
    bytesAt_frame hFrame (by simpa [externalLegacyWrapBytes,externalHeaderValueBytes,vectorMovqBytes,
      externalHeaderStoreBytes,constructorInsertBytes,externalVexStoreBytes,
      constructorLoadBytes,externalMapMoveBytes,externalUnpackBytes,externalLegacyStoreBytes] using hWrapOwned) hcWrap
  have hn (offset width : Nat) (hfit : offset+width ≤ 32) :
      Mem.loadInt next.dmem (d.regs.r13.toBitVec+BitVec.ofNat 64 offset) width=
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+BitVec.ofNat 64 offset) width :=
    loadInt_window_frame d.dmem next.dmem d.regs.r13.toBitVec 32 offset width
      (fun i hi => hFrame _ (hNativeOwned i hi)) hfit
  have hSizeNext : Mem.loadInt next.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int) :=
    (hn 8 8 (by decide)).trans hSize
  have hPointerNext : Mem.loadInt next.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int) := by
    have hf := hn 0 8 (by decide)
    simp only [BitVec.add_zero] at hf
    exact hf.trans hPointer
  have hHeaderNext (i : BitVec 64) (hi : i.toNat < size.toNat) (h16 : i.toNat < 16) :
      Mem.loadInt next.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int) := by
    have hf := hn (i.toNat+16) 1 (by omega)
    have ha : d.regs.r13.toBitVec+BitVec.ofNat 64 (i.toNat+16)=d.regs.r13.toBitVec+i+16#64 := by
      simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
    rw [ha] at hf
    exact hf.trans (hHeader i hi h16)
  have hPayloadNext (i : BitVec 64) (hi : i.toNat < size.toNat) (h16 : 16 ≤ i.toNat) :
      Mem.loadInt next.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int) := by
    apply Eq.trans (loadInt_frame _ 1 hFrame ?_) (hPayload i hi h16)
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simpa only [BitVec.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] using hPayloadOwned i.toNat hi h16
  have hNativeApart : ∀ i, i < 32 → ∀ j, j < 24 →
      d.regs.r13.toBitVec+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j :=
    fun i hi j hj => hSeparate _ (hNativeOwned i hi) j hj
  have hPayloadApart : ∀ i, i < size.toNat → 16 ≤ i → ∀ j, j < 24 →
      mapped.toBitVec+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j :=
    fun i hi h16 j hj => hSeparate _ (hPayloadOwned i hi h16) j hj
  have hClassNext : Mem.loadInt next.dmem (next.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int) := by
    rw [hsp]
    exact (loadInt_frame _ 8 hFrame hClassOwned).trans hClass
  have hwrapRun := external_legacy_wrap_store_loaded execute owned fsBase next classPointer (pc+22) stop
    oldHead oldPair fuel post hwrap hc hWrapOwned hSeparate hsWrap hClassNext hHead hPair
  rw [show (pc+5+5)+12=pc+22 by simp only [Int64.add_assoc]; rfl]
  apply hwrapRun
  intro hWrapFrame
  have hFinalFrame : OpenLoopFrame owned d (externalLegacyWrapData classPointer next) :=
    ⟨fun p hp => (hWrapFrame p hp).trans (hFrame p hp),hAbi.stack,hAbi.path,
      hAbi.r12,hAbi.r13,hAbi.r14,hAbi.r15⟩
  have hMap : MapMemory (externalLegacyWrapData classPointer next).dmem next.regs.rbx d.regs.r13 mapped size byte := by
    change MapMemory (externalObjectMemory next.dmem next.regs.rbx classPointer next.regs.r13)
      next.regs.rbx d.regs.r13 mapped size byte
    rw [h13]
    exact external_object_mapMemory_tail next.dmem next.regs.rbx classPointer d.regs.r13 mapped size byte
      hSizeNext hPointerNext hHeaderNext hPayloadNext hNativeApart hPayloadApart
  have hFields := external_object_fields next.dmem next.regs.rbx classPointer next.regs.r13
  have hResult : ExternalMapResult owned d classPointer d.regs.r13 mapped size byte (externalLegacyWrapData classPointer next) := by
    constructor
    · exact hFinalFrame
    · change t.data.regs.rax ≠ 0
      exact halloc.nonnull
    · change Mem.loadInt (externalObjectMemory next.dmem next.regs.rbx classPointer next.regs.r13)
        next.regs.rbx.toBitVec 8=some (externalObjectHeader.toNat : Int)
      exact hFields.1
    · change Mem.loadInt (externalObjectMemory next.dmem next.regs.rbx classPointer next.regs.r13)
        (next.regs.rbx.toBitVec+8#64) 8=some (classPointer.toNat : Int)
      exact hFields.2.1
    · change MapMemory (externalLegacyWrapData classPointer next).dmem next.regs.rbx d.regs.r13 mapped size byte
      exact hMap
  have hCallApart : ∀ i, i < 8 → ∀ j, j < 24 →
      next.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i ≠ next.regs.rbx.toBitVec+BitVec.ofNat 64 j := by
    intro i hi j hj
    exact halloc.heapCallSeparate i hi j hj
  have hResources : ExternalMapResources owned d classPointer d.regs.r13 mapped size byte (externalLegacyWrapData classPointer next) :=
    external_map_resources_of_memory owned d next (externalLegacyWrapData classPointer next) classPointer d.regs.r13 mapped size
      classPointer next.regs.r13 byte hResult rfl rfl rfl halloc.callSlot hCallApart
  simpa only [Int64.add_assoc,show (22+32 : Int64)=54 by decide] using cont (externalLegacyWrapData classPointer next) hResources

theorem external_legacy_alloc_wrap_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true))
    (hGuardOwned : ∀ i, i < (externalAllocGuardBytes true).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
      BytesAt e.dmem (pc+22).toBitVec externalLegacyWrapBytes →
      execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩)
    (hcWrap : BytesAt d.dmem (pc+22).toBitVec externalLegacyWrapBytes)
    (hWrapOwned : ∀ i, i < 32 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i))
    (hsWrap : ∀ off : Nat, off ∈ [0,6,11,21,24,28] → (pc+22)+.ofNat off ≠ stop)
    (hClass : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int))
    (hClassOwned : ∀ i, i < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i))
    (hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int))
    (hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int))
    (hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int))
    (hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
      Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int))
    (hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (cont : ∀ e : MachineData, ExternalMapResult owned d classPointer d.regs.r13 mapped size byte e →
      runsWith execute stop post fuel ⟨e,pc+54⟩) :
    runsWith execute stop post (fuel+12) ⟨d,pc⟩ := by
  exact external_legacy_alloc_wrap_resources_loaded
    execute owned fsBase available runtime d classPointer mapped size byte pc entry stop a b c z
    oldCallSlot fuel post hargs hcall hruntime hguard hcArgs hcCall hcGuard hGuardOwned
    hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract hwrap hcWrap
    hWrapOwned hsWrap hClass hClassOwned hSize hPointer hHeader hPayload hNativeOwned hPayloadOwned
    (fun e hr => cont e hr.toExternalMapResult)


end Mochi.Machine.Mmap
