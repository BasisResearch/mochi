import MochiMmap.HeartbeatIOFinish
import MochiMmap.IOFrame

namespace Mochi.Machine.Mmap

/-- Existing physical code and ABI resources for the complete error IO return. -/
structure ErrorHeartbeatInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC : Int64)
    where
  available : MachineData → Prop
  runtime : MachineState → Effects
  pc : Int64
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCallSlot : Int
  canary : Int
  hargs : ∀ e : MachineData, BytesAt e.dmem pc.toBitVec (objectAllocArgsBytes false) →
      execute ⟨e,pc⟩=stepWith (fetchG fsBase) ⟨e,pc⟩
  hcall : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,pc+5⟩=stepWith fetchF ⟨e,pc+5⟩
  hruntime : ∀ e : MachineData, execute ⟨e,entry⟩=runtime ⟨e,entry⟩
  hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec errorAllocGuardBytes →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩
  hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes true) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩
  hload : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩
  hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem (((pc+19)+17)+8).toBitVec canaryCheckBytes →
      execute ⟨e,(((pc+19)+17)+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+8)+.ofNat off⟩
  hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem (((pc+19)+17)+23).toBitVec (openReturnBytes large) →
      execute ⟨e,(((pc+19)+17)+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+23)+.ofNat off⟩
  hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false)
  hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z]
  hcGuard : BytesAt d.dmem (pc+5+5).toBitVec errorAllocGuardBytes
  hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes true)
  hcEpilogue : BytesAt d.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large)
  hGuardOwned : ∀ i, i < errorAllocGuardBytes.length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i)
  hEpilogueOwned : ∀ i, i < 37 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i)
  hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i)
  hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i)
  hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i)
  hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  ht : entry=pc+5+5+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+5 ≠ stop
  hsEntry : entry ≠ stop
  hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop
  hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop
  hsEpilogue : ∀ off : Nat, off < 37 → ((pc+19)+17)+.ofNat off ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot
  halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract owned available entry runtime
  hStack : OpenReturnStack large d caller stop
  hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary
  hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary
  heartbeatEntry : Int64
  ha : UInt8
  hb : UInt8
  hc : UInt8
  hz : UInt8
  live : MachineData → Prop
  heartbeatAvailable : MachineData → Prop
  heartbeatRuntime : MachineState → Effects
  hPC : pc=heartbeatPC+5
  hHeartbeatCode : execute ⟨d,heartbeatPC⟩=stepWith fetchF ⟨d,heartbeatPC⟩
  hHeartbeatRuntime : execute ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩=
      heartbeatRuntime ⟨nearCallData d (heartbeatPC+5),heartbeatEntry⟩
  hcHeartbeat : BytesAt d.dmem heartbeatPC.toBitVec [0xe8,ha,hb,hc,hz]
  htHeartbeat : heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz
  hsHeartbeat : heartbeatPC ≠ stop
  hsHeartbeatEntry : heartbeatEntry ≠ stop
  hHeartbeatAvailable : heartbeatAvailable (nearCallData d (heartbeatPC+5))
  hHeartbeatContract : HeartbeatContract owned live heartbeatAvailable heartbeatEntry heartbeatRuntime
  hArgsOwned : ∀ i, i < 5 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  hCallOwned : ∀ i, i < 5 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hLiveSlot : ∀ e, OpenLoopFrame owned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  hAllocAvailable : ∀ e, OpenLoopFrame owned d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5))

/-- The actual heartbeat, IO allocation and caller restoration execute finitely. -/
theorem ErrorHeartbeatInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC : Int64)
    (inputs : ErrorHeartbeatInputs execute owned large fsBase d caller stop heartbeatPC) :
    runsWith execute stop (IOObjectReturn owned d.dmem caller true d.regs.rbx)
      19 ⟨d,heartbeatPC⟩ := by
  exact heartbeat_error_finish_loaded
    execute owned large fsBase inputs.available
    inputs.runtime d caller inputs.pc inputs.entry
    stop inputs.a inputs.b inputs.c inputs.z
    inputs.oldCallSlot inputs.canary inputs.hargs inputs.hcall inputs.hruntime
    inputs.hguard inputs.hwords inputs.hload inputs.hcheck inputs.hreturn
    inputs.hcArgs inputs.hcCall inputs.hcGuard inputs.hcWords inputs.hcEpilogue
    inputs.hGuardOwned inputs.hWordsOwned inputs.hEpilogueOwned inputs.hStackOwned inputs.hTlsOwned
    inputs.hCanaryOwned inputs.hStackSeparate inputs.ht inputs.hsArgs inputs.hsCall
    inputs.hsEntry inputs.hsGuard inputs.hsWords inputs.hsEpilogue inputs.hslot
    inputs.halign inputs.hcontract inputs.hStack inputs.hTls inputs.hCanary
    heartbeatPC inputs.heartbeatEntry inputs.ha inputs.hb inputs.hc
    inputs.hz inputs.live inputs.heartbeatAvailable inputs.heartbeatRuntime inputs.hPC
    inputs.hHeartbeatCode inputs.hHeartbeatRuntime inputs.hcHeartbeat inputs.htHeartbeat inputs.hsHeartbeat
    inputs.hsHeartbeatEntry inputs.hHeartbeatAvailable inputs.hHeartbeatContract inputs.hArgsOwned inputs.hCallOwned
    inputs.hLiveSlot inputs.hAllocAvailable


end Mochi.Machine.Mmap
