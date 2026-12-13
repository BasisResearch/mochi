import MochiMmap.OnceNative
import MochiMmap.InitResources
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Native once glue and physical callback resources, without any C-code equations. -/
structure OnceRuntimeResources {World : Type}
    (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    where
  ready : MachineData → Prop
  callbackPhysical : ∀ e, ready e → InitRuntimeResources
    owned preserved preResources available runtime e base foreachEntry finalizerEntry registerEntry slot callbackReturn
  oldCall : Int
  callSlot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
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

/-- Fetched C-call and callback equations instantiate both native once outcomes. -/
def OnceRuntimeResources.inputs {World : Type}
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (resources : OnceRuntimeResources (shimCpu fsBase isScalar isExternal native)
      external world owned preserved preResources available runtime d callPC onceEntry
      base foreachEntry finalizerEntry registerEntry slot callbackReturn live shimPC)
    (oa ob oc oz : UInt8) (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hCall : BytesAt d.dmem callPC.toBitVec [0xe8,oa,ob,oc,oz])
    (hCallTarget : onceEntry=callPC+5+rel32Offset oa ob oc oz)
    (hCallback : ∀ e, resources.ready e → BytesAt e.dmem base.toBitVec
      (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd))
    (hForeach : foreachEntry=base+15+rel32Offset fa fb fc fd)
    (hFinalizer : finalizerEntry=base+22+rel32Offset za zb zc zd)
    (hRegister : registerEntry=base+27+rel32Offset ca cb cc cd)
    (hSlot : slot=base+34+rel32Offset sa sb sc sd)
    (hScope : ∀ offset, offset < 39 → Elf.ShimAddress image bias (base+.ofNat offset))
    (hCallScope : Elf.ShimAddress image bias callPC)
    (hScalar : ∀ offset, offset < 39 → isScalar (base+.ofNat offset)=true)
    (hCallScalar : isScalar callPC=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hRegisterExternal : isExternal registerEntry=false) (hRegisterNative : native registerEntry=some runtime)
    (onceRuntime : MachineState → Effects) (hOnceNative : native onceEntry=some onceRuntime)
    : OnceNativeInputs (shimCpu fsBase isScalar isExternal native)
      external world owned preserved preResources available runtime d callPC onceEntry
      base foreachEntry finalizerEntry registerEntry slot callbackReturn live shimPC := {
  ready := resources.ready
  oldCall := resources.oldCall
  callSlot := resources.callSlot
  dispatch := resources.dispatch
  resume := resources.resume
  oa := oa
  ob := ob
  oc := oc
  oz := oz
  fa := fa
  fb := fb
  fc := fc
  fd := fd
  za := za
  zb := zb
  zc := zc
  zd := zd
  ca := ca
  cb := cb
  cc := cc
  cd := cd
  sa := sa
  sb := sb
  sc := sc
  sd := sd
  callCode := by
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨d,callPC⟩
      hCallScalar (hExternal _ hCallScope) (hNative _ hCallScope)]
    apply constructor_call fsBase ⟨d,callPC⟩
    simpa using hCall 0 (by simp)
  callBytes := hCall
  callTarget := hCallTarget
  callDistinct := by
    intro hEqual
    have hNone := hNative callPC hCallScope
    rw [hEqual,hOnceNative] at hNone
    contradiction
  callbackInputs := fun e hReady =>
    (resources.callbackPhysical e hReady).inputs image bias fsBase isScalar isExternal native
      owned preserved preResources available runtime e base foreachEntry finalizerEntry registerEntry slot callbackReturn
      hScope hScalar hExternal hNative hRegisterExternal hRegisterNative
  callbackBytes := hCallback
  foreachTarget := hForeach
  finalizerTarget := hFinalizer
  registerTarget := hRegister
  slotTarget := hSlot
}

/-- The complete ELF supplies the actual once CALL and initializer for both native outcomes. -/
theorem OnceRuntimeResources.from_elf {World : Type}
    (image : Elf.Input) (bias : Nat)
    (openSymtab openSymbol openLoad : Nat) (openPlacement : Elf.Placement)
    (initSymtab initSymbol initLoad : Nat) (initPlacement : Elf.Placement) (callOffset : Nat)
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects))
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop)
    (resources : OnceRuntimeResources (shimCpu fsBase isScalar isExternal native)
      external world owned preserved preResources available runtime d callPC onceEntry
      base foreachEntry finalizerEntry registerEntry slot callbackReturn live (Elf.ShimAddress image bias))
    (oa ob oc oz : UInt8) (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hOpen : Elf.locateSymbol image "mochi_mmap_open".toUTF8.data.toList
      openSymtab openSymbol openLoad=some openPlacement)
    (hInit : Elf.locateSymbol image "map_init".toUTF8.data.toList
      initSymtab initSymbol initLoad=some initPlacement)
    (hCallBase : callPC=Int64.ofNat (bias+openPlacement.virtualAddress+callOffset))
    (hInitBase : base=Int64.ofNat (bias+initPlacement.virtualAddress))
    (hText : Elf.TextLoaded image openPlacement.textOffset openPlacement.textAddress openPlacement.textSize bias d.dmem)
    (hCallbackText : ∀ e, resources.ready e →
      Elf.TextLoaded image initPlacement.textOffset initPlacement.textAddress initPlacement.textSize bias e.dmem)
    (hCallCount : callOffset+5 ≤ openPlacement.size) (hInitCount : 39 ≤ initPlacement.size)
    (hCallCode : image.slice (openPlacement.fileOffset+callOffset) 5=[0xe8,oa,ob,oc,oz])
    (hInitCode : image.slice initPlacement.fileOffset 39=
      initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)
    (hCallTarget : onceEntry=callPC+5+rel32Offset oa ob oc oz)
    (hForeach : foreachEntry=base+15+rel32Offset fa fb fc fd)
    (hFinalizer : finalizerEntry=base+22+rel32Offset za zb zc zd)
    (hRegister : registerEntry=base+27+rel32Offset ca cb cc cd)
    (hSlot : slot=base+34+rel32Offset sa sb sc sd)
    (hScalar : ∀ offset, offset < 39 → isScalar (base+.ofNat offset)=true)
    (hCallScalar : isScalar callPC=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hRegisterExternal : isExternal registerEntry=false) (hRegisterNative : native registerEntry=some runtime)
    (onceRuntime : MachineState → Effects) (hOnceNative : native onceEntry=some onceRuntime) :
    Eventually (worldWithCpu (shimCpu fsBase isScalar isExternal native) external)
      (fun final => final.cpu.pc=callPC+5 ∧
        OnceNativeReturn owned d slot foreachEntry finalizerEntry live final.cpu ∧ final.world=world)
      ⟨⟨d,callPC⟩,world⟩ := by
  have hCallLoaded := Elf.symbol_fragment_loaded image "mochi_mmap_open".toUTF8.data.toList
    openSymtab openSymbol openLoad openPlacement bias callOffset 5 d.dmem hOpen hText hCallCount
  have hCall : BytesAt d.dmem callPC.toBitVec [0xe8,oa,ob,oc,oz] := by
    simpa only [hCallBase, Int64.toBitVec_ofNat', hCallCode] using hCallLoaded
  have hCallback (e : MachineData) (hReady : resources.ready e) : BytesAt e.dmem base.toBitVec
      (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd) := by
    have hLoaded := Elf.symbol_prefix_loaded image "map_init".toUTF8.data.toList
      initSymtab initSymbol initLoad initPlacement bias 39 e.dmem hInit (hCallbackText e hReady) hInitCount
    simpa only [hInitBase, Int64.toBitVec_ofNat', hInitCode] using hLoaded
  have hScope (offset : Nat) (hOffset : offset < 39) :
      Elf.ShimAddress image bias (base+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias "map_init".toUTF8.data.toList
      initSymtab initSymbol initLoad initPlacement (by decide) hInit offset (by omega)
    simpa only [hInitBase, Int64.ofNat_add] using h
  have hCallScope : Elf.ShimAddress image bias callPC := by
    rw [hCallBase]
    exact Elf.shim_symbol_span image bias "mochi_mmap_open".toUTF8.data.toList
      openSymtab openSymbol openLoad openPlacement (by decide) hOpen callOffset (by omega)
  let inputs := resources.inputs image bias fsBase isScalar isExternal native
    external world owned preserved preResources available runtime d callPC onceEntry
    base foreachEntry finalizerEntry registerEntry slot callbackReturn live (Elf.ShimAddress image bias)
    oa ob oc oz fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd
    hCall hCallTarget hCallback hForeach hFinalizer hRegister hSlot hScope hCallScope hScalar hCallScalar
    hExternal hNative hRegisterExternal hRegisterNative onceRuntime hOnceNative
  exact inputs.complete (shimCpu fsBase isScalar isExternal native)
    external world owned preserved preResources available runtime d callPC onceEntry
    base foreachEntry finalizerEntry registerEntry slot callbackReturn live (Elf.ShimAddress image bias)

end Mochi.Machine.Mmap