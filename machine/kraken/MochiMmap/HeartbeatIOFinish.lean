import MochiMmap.IOAllocFinish
import MochiMmap.HeartbeatCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- A prior selected-memory frame composes with the complete physical IO return. -/
theorem IOObjectReturn.memory_frame {owned : BitVec 64 → Prop} {before original : DataMem}
    {caller : MachineData} {error : Bool} {payload : UInt64} {t : MachineState}
    (h : IOObjectReturn owned before caller error payload t)
    (hMemory : ∀ p, owned p → before.get? p=original.get? p) :
    IOObjectReturn owned original caller error payload t := by
  refine ⟨?_,h.nonnull,h.header,h.payloadWord,h.tag⟩
  exact ⟨h.frame.value,fun p hp => (h.frame.memory p hp).trans (hMemory p hp),h.frame.stack,
    h.frame.rbx,h.frame.rbp,h.frame.r12,h.frame.r13,h.frame.r14,h.frame.r15⟩

/-- The emitted heartbeat CALL composes with actual allocation, both IO stores,
TLS canary check and complete caller restoration in nineteen steps. -/
theorem heartbeat_error_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot canary : Int)
    (hargs : ∀ e : MachineData, BytesAt e.dmem pc.toBitVec (objectAllocArgsBytes false) →
      execute ⟨e,pc⟩=stepWith (fetchG fsBase) ⟨e,pc⟩)
    (hcall : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,pc+5⟩=stepWith fetchF ⟨e,pc+5⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩=runtime ⟨e,entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec errorAllocGuardBytes →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes true) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem (((pc+19)+17)+8).toBitVec canaryCheckBytes →
      execute ⟨e,(((pc+19)+17)+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem (((pc+19)+17)+23).toBitVec (openReturnBytes large) →
      execute ⟨e,(((pc+19)+17)+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+23)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec errorAllocGuardBytes)
    (hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes true))
    (hcEpilogue : BytesAt d.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large))
    (hGuardOwned : ∀ i, i < errorAllocGuardBytes.length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → ((pc+19)+17)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary)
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
    (hHeartbeatContract : HeartbeatContract owned live heartbeatAvailable heartbeatEntry heartbeatRuntime)
    (hArgsOwned : ∀ i, i < 5 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hCallOwned : ∀ i, i < 5 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hLiveSlot : ∀ e, OpenLoopFrame owned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word)
    (hAllocAvailable : ∀ e, OpenLoopFrame owned d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5))) :
    runsWith execute stop (IOObjectReturn owned d.dmem caller true d.regs.rbx)
      19 ⟨d,heartbeatPC⟩ := by
  have hHeartbeatAlign : (nearCallData d (heartbeatPC+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,objectAllocArgsData] using halign
  apply heartbeat_call_loaded execute owned live heartbeatAvailable heartbeatRuntime d heartbeatPC
    heartbeatEntry stop ha hb hc hz oldCallSlot 17 _ hHeartbeatCode hHeartbeatRuntime hcHeartbeat
    htHeartbeat hsHeartbeat hsHeartbeatEntry hslot hHeartbeatAvailable hHeartbeatAlign hHeartbeatContract
  intro t hpc hreturned hlive
  have hf := ByteReturn.nearLoopFrame owned d (heartbeatPC+5) _ t hreturned hStackSeparate
  have hcArgsNew : BytesAt t.data.dmem pc.toBitVec (objectAllocArgsBytes false) :=
    bytesAt_frame hf.memory (by simpa [objectAllocArgsBytes] using hArgsOwned) hcArgs
  have hcCallNew : BytesAt t.data.dmem (pc+5).toBitVec [0xe8,a,b,c,z] :=
    bytesAt_frame hf.memory (by simpa using hCallOwned) hcCall
  have hcGuardNew : BytesAt t.data.dmem (pc+5+5).toBitVec errorAllocGuardBytes :=
    bytesAt_frame hf.memory hGuardOwned hcGuard
  have hcWordsNew : BytesAt t.data.dmem (pc+19).toBitVec (ioResultWordsBytes true) :=
    bytesAt_frame hf.memory (by simpa [ioResultWordsBytes,ioResultHeaderBytes] using hWordsOwned) hcWords
  have hcEpilogueNew : BytesAt t.data.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large) :=
    bytesAt_frame hf.memory (by cases large <;> simpa [openEpilogueBytes,canaryCheckBytes,
      canaryLoadBytes,canarySubBytes,openReturnBytes] using hEpilogueOwned) hcEpilogue
  have hStackNew : OpenReturnStack large t.data caller stop :=
    OpenReturnStack.frame owned large d t.data caller stop hStack hf.stack hf.r14 hf.r15 hf.memory (by
      intro offset ho i hi
      have hbound : offset ≤ 32 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hStackOwned (offset+i) (by omega))
  have hTlsNew := (loadInt_frame _ 8 hf.memory hTlsOwned).trans hTls
  have hCanaryNew : Mem.loadInt t.data.dmem
      (t.data.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary := by
    rw [hf.stack]
    exact (loadInt_frame _ 8 hf.memory hCanaryOwned).trans hCanary
  have hSeparateNew : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ t.data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa only [hf.stack] using hStackSeparate
  have hAlignNew : (nearCallData (objectAllocArgsData false t.data) (pc+5+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,objectAllocArgsData,hf.stack] using halign
  obtain ⟨allocWord,hAllocWord⟩ := hLiveSlot t.data hf hlive
  have hrun := error_alloc_finish_loaded execute owned large fsBase available runtime t.data caller
    pc entry stop a b c z allocWord canary (hargs _ hcArgsNew) (hcall _ hcCallNew) (hruntime _)
    hguard hwords hload hcheck hreturn hcArgsNew hcCallNew hcGuardNew hcWordsNew hcEpilogueNew
    hGuardOwned hWordsOwned hEpilogueOwned (by simpa only [hf.stack] using hStackOwned) hTlsOwned
    (by simpa only [hf.stack] using hCanaryOwned) hSeparateNew ht hsArgs hsCall hsEntry hsGuard
    hsWords hsEpilogue hAllocWord (hAllocAvailable t.data hf hlive) hAlignNew hcontract
    hStackNew hTlsNew hCanaryNew
  have hbx : t.data.regs.rbx=d.regs.rbx := hreturned.rbx
  have hFinal : runsWith execute stop (IOObjectReturn owned d.dmem caller true d.regs.rbx)
      17 ⟨t.data,pc⟩ := by
    apply runsWith_post_mono (fun final hr => ?_) hrun
    rw [hbx] at hr
    exact hr.memory_frame hf.memory
  change runsWith execute stop (IOObjectReturn owned d.dmem caller true d.regs.rbx) 17 ⟨t.data,t.pc⟩
  rw [hpc,← hPC]
  exact hFinal

/-- The emitted success heartbeat CALL, allocation, stores, jump, canary check
and complete caller return retain the saved-header mapping in twenty steps. -/
theorem heartbeat_io_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (map mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot canary : Int)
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
    (hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hJumpOwned : ∀ i, i < 2 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned ((ioSuccessEpiloguePC large (pc+19)).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsJump : (pc+19)+17 ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → (ioSuccessEpiloguePC large (pc+19))+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary)
    (hMap : MapMemory d.dmem d.regs.rbx map mapped size byte)
    (hObjectOwned : ∀ i, i < 24 → owned (d.regs.rbx.toBitVec+BitVec.ofNat 64 i))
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
    (hHeartbeatContract : HeartbeatContract owned live heartbeatAvailable heartbeatEntry heartbeatRuntime)
    (hArgsOwned : ∀ i, i < 5 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hCallOwned : ∀ i, i < 5 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hLiveSlot : ∀ e, OpenLoopFrame owned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word)
    (hAllocAvailable : ∀ e, OpenLoopFrame owned d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5))) :
    runsWith execute stop (fun final =>
      IOObjectReturn owned d.dmem caller false d.regs.rbx final ∧
      MapMemory final.data.dmem d.regs.rbx map mapped size byte) 20 ⟨d,heartbeatPC⟩ := by
  have hHeartbeatAlign : (nearCallData d (heartbeatPC+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,objectAllocArgsData] using halign
  apply heartbeat_call_loaded execute owned live heartbeatAvailable heartbeatRuntime d heartbeatPC
    heartbeatEntry stop ha hb hc hz oldCallSlot 18 _ hHeartbeatCode hHeartbeatRuntime hcHeartbeat
    htHeartbeat hsHeartbeat hsHeartbeatEntry hslot hHeartbeatAvailable hHeartbeatAlign hHeartbeatContract
  intro t hpc hreturned hlive
  have hf := ByteReturn.nearLoopFrame owned d (heartbeatPC+5) _ t hreturned hStackSeparate
  have hcArgsNew : BytesAt t.data.dmem pc.toBitVec (objectAllocArgsBytes false) :=
    bytesAt_frame hf.memory (by simpa [objectAllocArgsBytes] using hArgsOwned) hcArgs
  have hcCallNew : BytesAt t.data.dmem (pc+5).toBitVec [0xe8,a,b,c,z] :=
    bytesAt_frame hf.memory (by simpa using hCallOwned) hcCall
  have hcGuardNew : BytesAt t.data.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) :=
    bytesAt_frame hf.memory hGuardOwned hcGuard
  have hcWordsNew : BytesAt t.data.dmem (pc+19).toBitVec (ioResultWordsBytes false) :=
    bytesAt_frame hf.memory (by simpa [ioResultWordsBytes,ioResultHeaderBytes] using hWordsOwned) hcWords
  have hcJumpNew : BytesAt t.data.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) :=
    bytesAt_frame hf.memory (by simpa [ioSuccessJumpBytes] using hJumpOwned) hcJump
  have hcEpilogueNew : BytesAt t.data.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) :=
    bytesAt_frame hf.memory (by cases large <;> simpa [openEpilogueBytes,canaryCheckBytes,
      canaryLoadBytes,canarySubBytes,openReturnBytes] using hEpilogueOwned) hcEpilogue
  have hStackNew : OpenReturnStack large t.data caller stop :=
    OpenReturnStack.frame owned large d t.data caller stop hStack hf.stack hf.r14 hf.r15 hf.memory (by
      intro offset ho i hi
      have hbound : offset ≤ 32 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hStackOwned (offset+i) (by omega))
  have hTlsNew := (loadInt_frame _ 8 hf.memory hTlsOwned).trans hTls
  have hCanaryNew : Mem.loadInt t.data.dmem
      (t.data.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary := by
    rw [hf.stack]
    exact (loadInt_frame _ 8 hf.memory hCanaryOwned).trans hCanary
  have hSeparateNew : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ t.data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa only [hf.stack] using hStackSeparate
  have hAlignNew : (nearCallData (objectAllocArgsData false t.data) (pc+5+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,objectAllocArgsData,hf.stack] using halign
  obtain ⟨allocWord,hAllocWord⟩ := hLiveSlot t.data hf hlive
  have hbx : t.data.regs.rbx=d.regs.rbx := hreturned.rbx
  have hMapNew : MapMemory t.data.dmem t.data.regs.rbx map mapped size byte := by
    rw [hbx]
    exact hMap.frame_tail (fun i hi => hf.memory _ (hObjectOwned i hi))
      (fun i hi => hf.memory _ (hNativeOwned i hi))
      (fun i hi h16 => hf.memory _ (hPayloadOwned i hi h16))
  have hrun := io_alloc_finish_loaded execute owned large fsBase available runtime t.data caller
    map mapped size byte pc entry stop a b c z allocWord canary
    (hargs _ hcArgsNew) (hcall _ hcCallNew) (hruntime _) hguard hwords hjump hload hcheck hreturn
    hcArgsNew hcCallNew hcGuardNew hcWordsNew hcJumpNew hcEpilogueNew hGuardOwned hWordsOwned hJumpOwned
    hEpilogueOwned (by simpa only [hf.stack] using hStackOwned) hTlsOwned
    (by simpa only [hf.stack] using hCanaryOwned) hSeparateNew ht hsArgs hsCall hsEntry hsGuard
    hsWords hsJump hsEpilogue hAllocWord (hAllocAvailable t.data hf hlive) hAlignNew hcontract
    hStackNew hTlsNew hCanaryNew hMapNew (by simpa only [hbx] using hObjectOwned)
    hNativeOwned hPayloadOwned
  have hFinal : runsWith execute stop (fun final =>
      IOObjectReturn owned d.dmem caller false d.regs.rbx final ∧
      MapMemory final.data.dmem d.regs.rbx map mapped size byte) 18 ⟨t.data,pc⟩ := by
    apply runsWith_post_mono (fun final hr => ?_) hrun
    rw [hbx] at hr
    exact ⟨hr.1.memory_frame hf.memory,hr.2⟩
  change runsWith execute stop (fun final =>
    IOObjectReturn owned d.dmem caller false d.regs.rbx final ∧
    MapMemory final.data.dmem d.regs.rbx map mapped size byte) 18 ⟨t.data,t.pc⟩
  rw [hpc,← hPC]
  exact hFinal

end Mochi.Machine.Mmap
