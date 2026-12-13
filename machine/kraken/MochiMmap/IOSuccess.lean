import MochiMmap.ExternalIOFinish

namespace Mochi.Machine.Mmap
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

/-- The wrapped object joins the selected caller memory for subsequent calls. -/
def externalSelected (owned : BitVec 64 → Prop) (d : MachineData) : BitVec 64 → Prop :=
  fun p => owned p ∨ ∃ j, j < 24 ∧ p = d.regs.rbx.toBitVec + BitVec.ofNat 64 j

/-- Concrete code, runtime and caller resources for the successful IO suffix. -/
structure IOFinishInputs
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (large : Bool)
    (fsBase : BitVec 64)
    (before : MachineData)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (map : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (stop : Int64)
    (heartbeatPC : Int64)
    where
  available : MachineData → Prop
  runtime : MachineState → Effects
  pc : Int64
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  canary : Int
  heartbeatEntry : Int64
  ha : UInt8
  hb : UInt8
  hc : UInt8
  hz : UInt8
  live : MachineData → Prop
  heartbeatAvailable : MachineData → Prop
  heartbeatRuntime : MachineState → Effects
  hargs : ∀ e : MachineData, BytesAt e.dmem pc.toBitVec (objectAllocArgsBytes false) →
          execute ⟨e,pc⟩=stepWith (fetchG fsBase) ⟨e,pc⟩
  hcall : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec [0xe8,a,b,c,z] →
          execute ⟨e,pc+5⟩=stepWith fetchF ⟨e,pc+5⟩
  hruntime : ∀ e : MachineData, execute ⟨e,entry⟩=runtime ⟨e,entry⟩
  hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
          BytesAt e.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) →
          execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩
  hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
          BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes false) →
          execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩
  hjump : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) →
          execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩
  hload : ∀ e : MachineData, BytesAt e.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) →
          execute ⟨e,ioSuccessEpiloguePC large (pc+19)⟩=stepWith (fetchG fsBase) ⟨e,ioSuccessEpiloguePC large (pc+19)⟩
  hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
          BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+8).toBitVec canaryCheckBytes →
          execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩=
            stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩
  hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
          BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+23).toBitVec (openReturnBytes large) →
          execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩=
            stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩
  hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false)
  hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z]
  hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large)
  hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes false)
  hcJump : BytesAt d.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large)
  hcEpilogue : BytesAt d.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large)
  hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length → (externalSelected owned d) ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hWordsOwned : ∀ i, i < 17 → (externalSelected owned d) ((pc+19).toBitVec+BitVec.ofNat 64 i)
  hJumpOwned : ∀ i, i < 2 → (externalSelected owned d) (((pc+19)+17).toBitVec+BitVec.ofNat 64 i)
  hEpilogueOwned : ∀ i, i < 37 → (externalSelected owned d) ((ioSuccessEpiloguePC large (pc+19)).toBitVec+BitVec.ofNat 64 i)
  hStackOwned : ∀ i, i < 40 → (externalSelected owned d)
          (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i)
  hTlsOwned : ∀ i, i < 8 → (externalSelected owned d) (fsBase+40#64+BitVec.ofNat 64 i)
  hCanaryOwned : ∀ i, i < 8 → (externalSelected owned d)
          (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i)
  ht : entry=pc+5+5+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+5 ≠ stop
  hsEntry : entry ≠ stop
  hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop
  hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop
  hsJump : (pc+19)+17 ≠ stop
  hsEpilogue : ∀ off : Nat, off < 37 → (ioSuccessEpiloguePC large (pc+19))+.ofNat off ≠ stop
  halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract (externalSelected owned d) available entry runtime
  hStack : OpenReturnStack large d caller stop
  hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary
  hCanary : Mem.loadInt d.dmem
          (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary
  hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i)
  hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)
  hPC : pc=heartbeatPC+5
  hHeartbeatCode : execute ⟨d,heartbeatPC⟩=stepWith fetchF ⟨d,heartbeatPC⟩
  hHeartbeatRuntime : execute ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩=
          heartbeatRuntime ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩
  hcHeartbeat : BytesAt d.dmem heartbeatPC.toBitVec [0xe8,ha,hb,hc,hz]
  htHeartbeat : heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz
  hsHeartbeat : heartbeatPC ≠ stop
  hsHeartbeatEntry : heartbeatEntry ≠ stop
  hHeartbeatAvailable : heartbeatAvailable (nearCallData d (heartbeatPC+5))
  hHeartbeatContract : HeartbeatContract (externalSelected owned d) live heartbeatAvailable heartbeatEntry heartbeatRuntime
  hArgsOwned : ∀ i, i < 5 → (externalSelected owned d) (pc.toBitVec+BitVec.ofNat 64 i)
  hCallOwned : ∀ i, i < 5 → (externalSelected owned d) ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hLiveSlot : ∀ e, OpenLoopFrame (externalSelected owned d) d e → live e →
          ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  hAllocAvailable : ∀ e, OpenLoopFrame (externalSelected owned d) d e → live e →
          available (nearCallData (objectAllocArgsData false e) (pc+5+5))
  hOldSeparate : ∀ p, owned p → ∀ i, i < 8 →
          p ≠ before.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- The inputs instantiate the existing complete twenty-step suffix. -/
theorem IOFinishInputs.complete
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (large : Bool)
    (fsBase : BitVec 64)
    (before : MachineData)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (map : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (stop : Int64)
    (heartbeatPC : Int64)
    (ctx : IOFinishInputs execute owned large fsBase before d caller classPointer map mapped size byte stop heartbeatPC)
    (hExternal : ExternalMapResources owned before classPointer map mapped size byte d) :
    runsWith execute stop
      (MappedIOObjectReturn owned before.dmem caller d.regs.rbx classPointer map mapped size byte)
      20 ⟨d, heartbeatPC⟩ := by
  exact external_io_finish_object_loaded
    execute owned (externalSelected owned d) large fsBase ctx.available
    ctx.runtime before d caller classPointer map
    mapped size byte ctx.pc ctx.entry stop
    ctx.a ctx.b ctx.c ctx.z ctx.canary ctx.hargs
    ctx.hcall ctx.hruntime ctx.hguard ctx.hwords ctx.hjump ctx.hload
    ctx.hcheck ctx.hreturn ctx.hcArgs ctx.hcCall ctx.hcGuard ctx.hcWords
    ctx.hcJump ctx.hcEpilogue ctx.hGuardOwned ctx.hWordsOwned ctx.hJumpOwned ctx.hEpilogueOwned
    ctx.hStackOwned ctx.hTlsOwned ctx.hCanaryOwned ctx.ht ctx.hsArgs ctx.hsCall
    ctx.hsEntry ctx.hsGuard ctx.hsWords ctx.hsJump ctx.hsEpilogue ctx.halign
    ctx.hcontract ctx.hStack ctx.hTls ctx.hCanary ctx.hNativeOwned ctx.hPayloadOwned
    heartbeatPC ctx.heartbeatEntry ctx.ha ctx.hb ctx.hc ctx.hz
    ctx.live ctx.heartbeatAvailable ctx.heartbeatRuntime ctx.hPC ctx.hHeartbeatCode ctx.hHeartbeatRuntime
    ctx.hcHeartbeat ctx.htHeartbeat ctx.hsHeartbeat ctx.hsHeartbeatEntry ctx.hHeartbeatAvailable ctx.hHeartbeatContract
    ctx.hArgsOwned ctx.hCallOwned ctx.hLiveSlot ctx.hAllocAvailable hExternal (fun _ => Iff.rfl)
    ctx.hOldSeparate


/-- The selected-memory definition is the existing wrapping handoff predicate. -/
theorem externalSelected_iff (owned : BitVec 64 → Prop) (d : MachineData) (p : BitVec 64) :
    externalSelected owned d p ↔
      owned p ∨ ∃ j, j < 24 ∧ p = d.regs.rbx.toBitVec + BitVec.ofNat 64 j := Iff.rfl

/-- Complete external allocation and wrapping continue through the actual
heartbeat, IO allocation and normal caller return. -/
theorem external_vex_alloc_io_loaded
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (entry : Int64)
    (stop : Int64)
    (a : UInt8)
    (b : UInt8)
    (c : UInt8)
    (z : UInt8)
    (oldCallSlot : Int)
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
    (hsArgs : pc ≠ stop)
    (hsCall : pc+5 ≠ stop)
    (hsEntry : entry ≠ stop)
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
    (contexts : ∀ e : MachineData,
      ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishInputs execute owned false fsBase d e caller
        classPointer d.regs.r13 mapped size byte stop (pc+51)) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      31 ⟨d,pc⟩ := by
  apply external_vex_alloc_wrap_resources_loaded
    execute owned fsBase available runtime d
    classPointer mapped size byte pc entry
    stop a b c z oldCallSlot
    20 (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final) hargs hcall hruntime hguard
    hcArgs hcCall hcGuard hGuardOwned hStackSeparate ht
    hsArgs hsCall hsEntry hsGuard hslot havailable
    halign hcontract hwrap hcWrap hWrapOwned hsWrap
    hClass hSize hPointer hHeader hPayload hNativeOwned
    hPayloadOwned
  intro e hExternal
  have hrun := IOFinishInputs.complete execute owned false fsBase d e caller
    classPointer d.regs.r13 mapped size byte stop (pc+51)
    (contexts e hExternal) hExternal
  exact runsWith_post_mono (fun final hfinal => ⟨e.regs.rbx,hfinal⟩) hrun
/-- Complete external allocation and wrapping continue through the actual
heartbeat, IO allocation and normal caller return. -/
theorem external_legacy_alloc_io_loaded
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (entry : Int64)
    (stop : Int64)
    (a : UInt8)
    (b : UInt8)
    (c : UInt8)
    (z : UInt8)
    (oldCallSlot : Int)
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
    (hsArgs : pc ≠ stop)
    (hsCall : pc+5 ≠ stop)
    (hsEntry : entry ≠ stop)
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
    (contexts : ∀ e : MachineData,
      ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishInputs execute owned true fsBase d e caller
        classPointer d.regs.r13 mapped size byte stop (pc+54)) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      32 ⟨d,pc⟩ := by
  apply external_legacy_alloc_wrap_resources_loaded
    execute owned fsBase available runtime d
    classPointer mapped size byte pc entry
    stop a b c z oldCallSlot
    20 (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final) hargs hcall hruntime hguard
    hcArgs hcCall hcGuard hGuardOwned hStackSeparate ht
    hsArgs hsCall hsEntry hsGuard hslot havailable
    halign hcontract hwrap hcWrap hWrapOwned hsWrap
    hClass hClassOwned hSize hPointer hHeader hPayload
    hNativeOwned hPayloadOwned
  intro e hExternal
  have hrun := IOFinishInputs.complete execute owned true fsBase d e caller
    classPointer d.regs.r13 mapped size byte stop (pc+54)
    (contexts e hExternal) hExternal
  exact runsWith_post_mono (fun final hfinal => ⟨e.regs.rbx,hfinal⟩) hrun

end Mochi.Machine.Mmap
