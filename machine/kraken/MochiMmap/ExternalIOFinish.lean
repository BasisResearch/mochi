import MochiMmap.ExternalReady
import MochiMmap.HeartbeatIOFinish

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The physical IO object and original caller frame retain any smaller
selected memory set. -/
theorem IOObjectReturn.mono {small large : BitVec 64 → Prop} {before : DataMem}
    {caller : MachineData} {error : Bool} {payload : UInt64} {t : MachineState}
    (h : IOObjectReturn large before caller error payload t)
    (hSubset : ∀ p, small p → large p) :
    IOObjectReturn small before caller error payload t := by
  refine ⟨?_,h.nonnull,h.header,h.payloadWord,h.tag⟩
  exact ⟨h.frame.value,fun p hp => h.frame.memory p (hSubset p hp),h.frame.stack,
    h.frame.rbx,h.frame.rbp,h.frame.r12,h.frame.r13,h.frame.r14,h.frame.r15⟩


/-- A physical successful constructor return includes the complete IO object,
its nonnull external payload, exact class/header words and saved file bytes. -/
structure MappedIOObjectReturn (owned : BitVec 64 → Prop) (before : DataMem)
    (caller : MachineData) (object classPointer map mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (final : MachineState) : Prop where
  io : IOObjectReturn owned before caller false object final
  objectNonnull : object ≠ 0
  objectHeader : Mem.loadInt final.data.dmem object.toBitVec 8=some (externalObjectHeader.toNat : Int)
  objectClass : Mem.loadInt final.data.dmem (object.toBitVec+8#64) 8=some (classPointer.toNat : Int)
  mapping : MapMemory final.data.dmem object map mapped size byte

/-- A complete IO return retaining the wrapped object transports both its
saved-header mapping and the original constructor caller frame. -/
theorem ExternalMapResources.io_object_return (owned selected : BitVec 64 → Prop)
    (before after caller : MachineData) (classPointer map mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (final : MachineState)
    (h : ExternalMapResources owned before classPointer map mapped size byte after)
    (hIO : IOObjectReturn selected after.dmem caller false after.regs.rbx final)
    (hOwned : ∀ p, owned p → selected p)
    (hObjectOwned : ∀ i, i < 24 → selected (after.regs.rbx.toBitVec+BitVec.ofNat 64 i))
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)) :
    MappedIOObjectReturn owned before.dmem caller after.regs.rbx classPointer map mapped size byte final := by
  refine ⟨(hIO.mono hOwned).memory_frame h.frame.memory,h.nonnull,?_,?_,?_⟩
  · exact (loadInt_frame _ 8 hIO.frame.memory
      (fun i hi => hObjectOwned i (by omega))).trans h.header
  · apply Eq.trans (loadInt_frame _ 8 hIO.frame.memory ?_) h.klass
    intro i hi
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hObjectOwned (8+i) (by omega)
  · exact hIO.mapMemory h.mapping hObjectOwned (fun i hi => hOwned _ (hNativeOwned i hi))
      (fun i hi h16 => hOwned _ (hPayloadOwned i hi h16))


theorem ExternalMapResources.io_return (owned selected : BitVec 64 → Prop)
    (before after caller : MachineData) (classPointer map mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (final : MachineState)
    (h : ExternalMapResources owned before classPointer map mapped size byte after)
    (hIO : IOObjectReturn selected after.dmem caller false after.regs.rbx final)
    (hOwned : ∀ p, owned p → selected p)
    (hObjectOwned : ∀ i, i < 24 → selected (after.regs.rbx.toBitVec+BitVec.ofNat 64 i))
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)) :
    IOObjectReturn owned before.dmem caller false after.regs.rbx final ∧
      MapMemory final.data.dmem after.regs.rbx map mapped size byte := by
  have hResult := h.io_object_return owned selected before after caller classPointer map mapped size byte
    final hIO hOwned hObjectOwned hNativeOwned hPayloadOwned
  exact ⟨hResult.io,hResult.mapping⟩

/-- The complete IO return also retains the external payload's exact class
and header words, with the same proved dynamic call resources. -/
theorem external_io_finish_object_loaded (execute : MachineState → Effects)
    (owned selected : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (before d caller : MachineData) (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (canary : Int)
    (hargs : ∀ e : MachineData, BytesAt e.dmem pc.toBitVec (objectAllocArgsBytes false) →
      execute ⟨e,pc⟩=stepWith (fetchG fsBase) ⟨e,pc⟩)
    (hcall : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,pc+5⟩=stepWith fetchF ⟨e,pc+5⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩=runtime ⟨e,entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes false) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩)
    (hjump : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) →
      execute ⟨e,ioSuccessEpiloguePC large (pc+19)⟩=stepWith (fetchG fsBase) ⟨e,ioSuccessEpiloguePC large (pc+19)⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+8).toBitVec canaryCheckBytes →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+23).toBitVec (openReturnBytes large) →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large))
    (hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes false))
    (hcJump : BytesAt d.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large))
    (hcEpilogue : BytesAt d.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large))
    (hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length → selected ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → selected ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hJumpOwned : ∀ i, i < 2 → selected (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → selected ((ioSuccessEpiloguePC large (pc+19)).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → selected
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → selected (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → selected
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsJump : (pc+19)+17 ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → (ioSuccessEpiloguePC large (pc+19))+.ofNat off ≠ stop)
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract selected available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary)
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (heartbeatPC heartbeatEntry : Int64) (ha hb hc hz : UInt8)
    (live heartbeatAvailable : MachineData → Prop) (heartbeatRuntime : MachineState → Effects)
    (hPC : pc=heartbeatPC+5)
    (hHeartbeatCode : execute ⟨d,heartbeatPC⟩=stepWith fetchF ⟨d,heartbeatPC⟩)
    (hHeartbeatRuntime : execute ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩=
      heartbeatRuntime ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩)
    (hcHeartbeat : BytesAt d.dmem heartbeatPC.toBitVec [0xe8,ha,hb,hc,hz])
    (htHeartbeat : heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz)
    (hsHeartbeat : heartbeatPC ≠ stop) (hsHeartbeatEntry : heartbeatEntry ≠ stop)
    (hHeartbeatAvailable : heartbeatAvailable (nearCallData d (heartbeatPC+5)))
    (hHeartbeatContract : HeartbeatContract selected live heartbeatAvailable heartbeatEntry heartbeatRuntime)
    (hArgsOwned : ∀ i, i < 5 → selected (pc.toBitVec+BitVec.ofNat 64 i))
    (hCallOwned : ∀ i, i < 5 → selected ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hLiveSlot : ∀ e, OpenLoopFrame selected d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word)
    (hAllocAvailable : ∀ e, OpenLoopFrame selected d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5)))
    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)
    (hSelected : ∀ p, selected p ↔ owned p ∨ ∃ j, j < 24 ∧ p=d.regs.rbx.toBitVec+BitVec.ofNat 64 j)
    (hOldSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ before.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    runsWith execute stop
      (MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte)
      20 ⟨d,heartbeatPC⟩ := by
  have hOwned : ∀ p, owned p → selected p := fun p hp => (hSelected p).mpr (Or.inl hp)
  have hObjectOwned : ∀ i, i < 24 → selected (d.regs.rbx.toBitVec+BitVec.ofNat 64 i) :=
    fun i hi => (hSelected _).mpr (Or.inr ⟨i,hi,rfl⟩)
  have hSeparate : ∀ p, selected p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    intro p hp i hi
    exact hExternal.call_separate owned before d classPointer map mapped size byte hOldSeparate
      p ((hSelected p).mp hp) i hi
  obtain ⟨oldCallSlot,hSlot⟩ := hExternal.callSlot
  have hrun := heartbeat_io_finish_loaded execute selected large fsBase available runtime d caller
    map mapped size byte pc entry stop a b c z oldCallSlot canary hargs hcall hruntime hguard hwords
    hjump hload hcheck hreturn hcArgs hcCall hcGuard hcWords hcJump hcEpilogue hGuardOwned hWordsOwned
    hJumpOwned hEpilogueOwned hStackOwned hTlsOwned hCanaryOwned hSeparate ht hsArgs hsCall hsEntry
    hsGuard hsWords hsJump hsEpilogue hSlot halign hcontract hStack hTls hCanary hExternal.mapping
    hObjectOwned (fun i hi => hOwned _ (hNativeOwned i hi))
    (fun i hi h16 => hOwned _ (hPayloadOwned i hi h16)) heartbeatPC heartbeatEntry ha hb hc hz live
    heartbeatAvailable heartbeatRuntime hPC hHeartbeatCode hHeartbeatRuntime hcHeartbeat htHeartbeat
    hsHeartbeat hsHeartbeatEntry hHeartbeatAvailable hHeartbeatContract hArgsOwned hCallOwned
    hLiveSlot hAllocAvailable
  apply runsWith_post_mono (fun final hr => ?_) hrun
  exact hExternal.io_object_return owned selected before d caller classPointer map mapped size byte final
    hr.1 hOwned hObjectOwned hNativeOwned hPayloadOwned


/-- The wrapped object's grown memory selection supplies the next actual CALL
slot and separation, then the complete heartbeat/IO return executes in twenty
steps and retains the original constructor frame and saved-header mapping. -/
theorem external_io_finish_loaded (execute : MachineState → Effects)
    (owned selected : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (before d caller : MachineData) (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (canary : Int)
    (hargs : ∀ e : MachineData, BytesAt e.dmem pc.toBitVec (objectAllocArgsBytes false) →
      execute ⟨e,pc⟩=stepWith (fetchG fsBase) ⟨e,pc⟩)
    (hcall : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,pc+5⟩=stepWith fetchF ⟨e,pc+5⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩=runtime ⟨e,entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes false) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩)
    (hjump : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) →
      execute ⟨e,ioSuccessEpiloguePC large (pc+19)⟩=stepWith (fetchG fsBase) ⟨e,ioSuccessEpiloguePC large (pc+19)⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+8).toBitVec canaryCheckBytes →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+23).toBitVec (openReturnBytes large) →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large))
    (hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes false))
    (hcJump : BytesAt d.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large))
    (hcEpilogue : BytesAt d.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large))
    (hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length → selected ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → selected ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hJumpOwned : ∀ i, i < 2 → selected (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → selected ((ioSuccessEpiloguePC large (pc+19)).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → selected
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → selected (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → selected
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsJump : (pc+19)+17 ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → (ioSuccessEpiloguePC large (pc+19))+.ofNat off ≠ stop)
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract selected available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary)
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i))
    (heartbeatPC heartbeatEntry : Int64) (ha hb hc hz : UInt8)
    (live heartbeatAvailable : MachineData → Prop) (heartbeatRuntime : MachineState → Effects)
    (hPC : pc=heartbeatPC+5)
    (hHeartbeatCode : execute ⟨d,heartbeatPC⟩=stepWith fetchF ⟨d,heartbeatPC⟩)
    (hHeartbeatRuntime : execute ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩=
      heartbeatRuntime ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩)
    (hcHeartbeat : BytesAt d.dmem heartbeatPC.toBitVec [0xe8,ha,hb,hc,hz])
    (htHeartbeat : heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz)
    (hsHeartbeat : heartbeatPC ≠ stop) (hsHeartbeatEntry : heartbeatEntry ≠ stop)
    (hHeartbeatAvailable : heartbeatAvailable (nearCallData d (heartbeatPC+5)))
    (hHeartbeatContract : HeartbeatContract selected live heartbeatAvailable heartbeatEntry heartbeatRuntime)
    (hArgsOwned : ∀ i, i < 5 → selected (pc.toBitVec+BitVec.ofNat 64 i))
    (hCallOwned : ∀ i, i < 5 → selected ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hLiveSlot : ∀ e, OpenLoopFrame selected d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word)
    (hAllocAvailable : ∀ e, OpenLoopFrame selected d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5)))
    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d)
    (hSelected : ∀ p, selected p ↔ owned p ∨ ∃ j, j < 24 ∧ p=d.regs.rbx.toBitVec+BitVec.ofNat 64 j)
    (hOldSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ before.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    runsWith execute stop (fun final =>
      IOObjectReturn owned before.dmem caller false d.regs.rbx final ∧
      MapMemory final.data.dmem d.regs.rbx map mapped size byte) 20 ⟨d,heartbeatPC⟩ := by
  have hResult := external_io_finish_object_loaded
    execute owned selected large fsBase available runtime before d caller classPointer map mapped
    size byte pc entry stop a b c z canary hargs hcall hruntime hguard hwords hjump hload hcheck
    hreturn hcArgs hcCall hcGuard hcWords hcJump hcEpilogue hGuardOwned hWordsOwned hJumpOwned
    hEpilogueOwned hStackOwned hTlsOwned hCanaryOwned ht hsArgs hsCall hsEntry hsGuard hsWords
    hsJump hsEpilogue halign hcontract hStack hTls hCanary hNativeOwned hPayloadOwned heartbeatPC
    heartbeatEntry ha hb hc hz live heartbeatAvailable heartbeatRuntime hPC hHeartbeatCode
    hHeartbeatRuntime hcHeartbeat htHeartbeat hsHeartbeat hsHeartbeatEntry hHeartbeatAvailable
    hHeartbeatContract hArgsOwned hCallOwned hLiveSlot hAllocAvailable hExternal hSelected
    hOldSeparate
  exact runsWith_post_mono (fun _ hr => ⟨hr.io,hr.mapping⟩) hResult

end Mochi.Machine.Mmap
