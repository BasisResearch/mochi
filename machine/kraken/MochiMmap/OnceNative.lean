import MochiMmap.OnceCallback
import MochiMmap.OpenLoopFrame

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- A supplied native-glue step starts outside the compiled shim. -/
def nativeTransition {World : Type}
    (transition : WorldState World → (WorldState World → Prop) → Prop)
    (shimPC : Int64 → Prop) (s : WorldState World) (post : WorldState World → Prop) : Prop :=
  ¬shimPC s.cpu.pc ∧ transition s post

/-- A native-only execution is an execution of the original world dispatcher. -/
theorem native_eventually {World : Type}
    (transition : WorldState World → (WorldState World → Prop) → Prop)
    (shimPC : Int64 → Prop) (post : WorldState World → Prop) (initial : WorldState World)
    (h : Eventually (nativeTransition transition shimPC) post initial) :
    Eventually transition post initial := by
  induction h with
  | done s hs => exact .done s hs
  | step s middle hStep _ ih => exact .step s middle hStep.2 ih

/-- A pthread_once return retains its original C caller and publishes a valid class. -/
def OnceNativeReturn (owned : BitVec 64 → Prop) (before : MachineData)
    (slot foreachEntry finalizerEntry : Int64) (live : MachineData → UInt64 → Prop)
    (final : MachineState) : Prop :=
  ∃ classPointer : UInt64,
    OpenLoopFrame owned before final.data ∧
    Mem.loadInt final.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
    ExternalClassMemory final.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64 ∧
    live final.data classPointer

/-- Native dispatch and resumption execute outside every supplied shim address.
The cold outcome supplies physical resources for the actual compiled initializer. -/
structure OnceNativeInputs {World : Type}
    (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop) where
  ready : MachineData → Prop
  oa : UInt8
  ob : UInt8
  oc : UInt8
  oz : UInt8
  oldCall : Int
  fa : UInt8
  fb : UInt8
  fc : UInt8
  fd : UInt8
  za : UInt8
  zb : UInt8
  zc : UInt8
  zd : UInt8
  ca : UInt8
  cb : UInt8
  cc : UInt8
  cd : UInt8
  sa : UInt8
  sb : UInt8
  sc : UInt8
  sd : UInt8
  callCode : optionalCpuEngine cpuStep ⟨d,callPC⟩=stepWith fetchF ⟨d,callPC⟩
  callBytes : BytesAt d.dmem callPC.toBitVec [0xe8,oa,ob,oc,oz]
  callTarget : onceEntry=callPC+5+rel32Offset oa ob oc oz
  callDistinct : callPC ≠ onceEntry
  callSlot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  callbackInputs : ∀ e, ready e → InitInputs (optionalCpuEngine cpuStep)
    owned preserved preResources available runtime e base foreachEntry finalizerEntry registerEntry slot callbackReturn
  callbackBytes : ∀ e, ready e → BytesAt e.dmem base.toBitVec
    (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)
  foreachTarget : foreachEntry=base+15+rel32Offset fa fb fc fd
  finalizerTarget : finalizerEntry=base+22+rel32Offset za zb zc zd
  registerTarget : registerEntry=base+27+rel32Offset ca cb cc cd
  slotTarget : slot=base+34+rel32Offset sa sb sc sd
  dispatch : Eventually (nativeTransition (worldWithCpu cpuStep external) shimPC)
    (fun t =>
      (t.cpu.pc=callPC+5 ∧ OnceNativeReturn owned d slot foreachEntry finalizerEntry live t.cpu ∧ t.world=world) ∨
      (t.cpu.pc=base ∧ ready t.cpu.data ∧ t.world=world))
    ⟨⟨nearCallData d (callPC+5),onceEntry⟩,world⟩
  resume : ∀ e, ready e → ∀ t : WorldState World,
    t.cpu.pc=callbackReturn →
    (∃ classPointer : UInt64,
      ByteReturn owned e classPointer.toUInt8 t.cpu ∧ t.cpu.data.regs.rax=classPointer ∧
      Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
      ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) →
    t.world=world →
    Eventually (nativeTransition (worldWithCpu cpuStep external) shimPC)
      (fun final => final.cpu.pc=callPC+5 ∧
        OnceNativeReturn owned d slot foreachEntry finalizerEntry live final.cpu ∧ final.world=world) t

/-- Both native once outcomes surround the actual CALL and checked callback instructions. -/
theorem OnceNativeInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (inputs : OnceNativeInputs cpuStep external world owned preserved preResources available runtime d callPC onceEntry
      base foreachEntry finalizerEntry registerEntry slot callbackReturn live shimPC) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=callPC+5 ∧
        OnceNativeReturn owned d slot foreachEntry finalizerEntry live final.cpu ∧ final.world=world)
      ⟨⟨d,callPC⟩,world⟩ := by
  have hCall := near_call_world cpuStep external d world callPC onceEntry inputs.oa inputs.ob inputs.oc inputs.oz
    inputs.oldCall inputs.callCode inputs.callBytes inputs.callTarget inputs.callDistinct inputs.callSlot
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  have hState : s=⟨⟨nearCallData d (callPC+5),onceEntry⟩,world⟩ := by
    rcases s with ⟨⟨e,nextPC⟩,w⟩
    rcases hs with ⟨hp,he,hw⟩
    dsimp only at hp he hw
    subst e nextPC w
    rfl
  subst s
  have hDispatch := native_eventually (worldWithCpu cpuStep external) shimPC _ _ inputs.dispatch
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hDispatch ?_
  intro t ht
  rcases ht with hWarm | ⟨hPC,hReady,hw⟩
  · exact .done t hWarm
  · have hBody := (inputs.callbackInputs t.cpu.data hReady).world_bytes cpuStep external world
      owned preserved preResources available runtime t.cpu.data
      base foreachEntry finalizerEntry registerEntry slot callbackReturn
      inputs.fa inputs.fb inputs.fc inputs.fd inputs.za inputs.zb inputs.zc inputs.zd
      inputs.ca inputs.cb inputs.cc inputs.cd inputs.sa inputs.sb inputs.sc inputs.sd
      (inputs.callbackBytes t.cpu.data hReady) inputs.foreachTarget inputs.finalizerTarget
      inputs.registerTarget inputs.slotTarget
    have hCurrent : Eventually (worldWithCpu cpuStep external)
        (fun final => final.cpu.pc=callbackReturn ∧
          (∃ classPointer : UInt64,
            ByteReturn owned t.cpu.data classPointer.toUInt8 final.cpu ∧ final.cpu.data.regs.rax=classPointer ∧
            Mem.loadInt final.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
            ExternalClassMemory final.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) ∧
          final.world=world) t := by
      rcases t with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hPC hw hBody
      subst nextPC w
      exact hBody
    refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCurrent ?_
    intro final hFinal
    exact native_eventually (worldWithCpu cpuStep external) shimPC _ _
      (inputs.resume t.cpu.data hReady final hFinal.1 hFinal.2.1 hFinal.2.2)


end Mochi.Machine.Mmap
