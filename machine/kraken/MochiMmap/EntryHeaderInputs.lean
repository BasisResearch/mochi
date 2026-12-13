import MochiMmap.OnceResources
import MochiMmap.HeaderScope
import MochiMmap.PrologueResources

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Native-only glue retains its transition when both CPUs agree outside the shim. -/
theorem nativeTransition_retarget {World : Type}
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (shimPC : Int64 → Prop)
    (hOutside : ∀ state : MachineState, ¬shimPC state.pc → cpuAfter state=cpuBefore state) :
    nativeTransition (worldWithCpu cpuAfter external) shimPC=
      nativeTransition (worldWithCpu cpuBefore external) shimPC := by
  funext state post
  apply propext
  constructor
  · intro ⟨outside,step⟩
    exact ⟨outside,by simpa only [worldWithCpu,hOutside state.cpu outside] using step⟩
  · intro ⟨outside,step⟩
    exact ⟨outside,by simpa only [worldWithCpu,hOutside state.cpu outside] using step⟩

/-- Physical initializer resources retain the nine-step C result under equal effects. -/
def InitInputs.retarget
    (executeBefore executeAfter : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (inputs : InitInputs executeBefore callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 39 →
      executeAfter ⟨e,base+.ofNat offset⟩=executeBefore ⟨e,base+.ofNat offset⟩)
    (hEntry : ∀ e : MachineData, executeAfter ⟨e,entry⟩=executeBefore ⟨e,entry⟩) :
    InitInputs executeAfter callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop := by
  refine { inputs with hcode := ?_, hruntime := ?_ }
  · intro e offset bound
    exact (hWindow e offset bound).trans (inputs.hcode e offset bound)
  · intro e
    exact (hEntry e).trans (inputs.hruntime e)

/-- The actual once CALL, initializer and native glue retain their original result. -/
def OnceNativeInputs.retarget {World : Type}
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (callPC onceEntry : Int64)
    (base foreachEntry finalizerEntry registerEntry slot callbackReturn : Int64)
    (live : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (inputs : OnceNativeInputs cpuBefore external world owned preserved preResources
      available runtime d callPC onceEntry base foreachEntry finalizerEntry registerEntry slot callbackReturn live shimPC)
    (hCall : optionalCpuEngine cpuAfter ⟨d,callPC⟩=optionalCpuEngine cpuBefore ⟨d,callPC⟩)
    (hCallback : ∀ e : MachineData, ∀ offset, offset < 39 →
      optionalCpuEngine cpuAfter ⟨e,base+.ofNat offset⟩=
        optionalCpuEngine cpuBefore ⟨e,base+.ofNat offset⟩)
    (hRegister : ∀ e : MachineData, optionalCpuEngine cpuAfter ⟨e,registerEntry⟩=
      optionalCpuEngine cpuBefore ⟨e,registerEntry⟩)
    (hOutside : ∀ state : MachineState, ¬shimPC state.pc → cpuAfter state=cpuBefore state) :
    OnceNativeInputs cpuAfter external world owned preserved preResources
      available runtime d callPC onceEntry base foreachEntry finalizerEntry registerEntry slot callbackReturn live shimPC := by
  refine { inputs with
    callCode := hCall.trans inputs.callCode
    callbackInputs := ?_
    dispatch := ?_
    resume := ?_
  }
  · intro e ready
    exact (inputs.callbackInputs e ready).retarget (optionalCpuEngine cpuBefore) (optionalCpuEngine cpuAfter)
      owned preserved preResources available runtime e base foreachEntry finalizerEntry registerEntry slot callbackReturn
      hCallback hRegister
  · rw [nativeTransition_retarget cpuBefore cpuAfter external shimPC hOutside]
    exact inputs.dispatch
  · intro e ready final nextPC represented worldReady
    rw [nativeTransition_retarget cpuBefore cpuAfter external shimPC hOutside]
    exact inputs.resume e ready final nextPC represented worldReady




/-- The composed header decoder leaves every CPU action outside the shim intact. -/
theorem headerCpu_outside_shim
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset : Nat) (base : Int64) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hCount : dispatchOffset+431 ≤ placement.size)
    (state : MachineState) (hOutside : ¬Elf.ShimAddress image bias state.pc) :
    headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native state=
      shimCpu fsBase isScalar isExternal native state := by
  have ordinary : headerOrdinary false base state.pc=false := by
    cases selected : headerOrdinary false base state.pc with
    | false => rfl
    | true =>
      exact False.elim (hOutside (headerOrdinary_shim image name symtab symbol load placement bias
        dispatchOffset base state.pc hName hSymbol hBase hCount selected))
  have tiny : headerTiny false base state.pc=false := by
    cases selected : headerTiny false base state.pc with
    | false => rfl
    | true =>
      exact False.elim (hOutside (headerTiny_shim image name symtab symbol load placement bias
        dispatchOffset base state.pc hName hSymbol hBase hCount selected))
  exact headerCpu_outside fsBase (headerOrdinary false base) (headerTiny false base)
    isScalar isExternal native state ordinary tiny




/-- The entry stack and TLS frame are preserved under equal fetched prefix effects. -/
def OpenPrologueResources.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (caller : MachineData) (base stop : Int64) (canary : UInt64)
    (inputs : OpenPrologueResources cpuBefore callerOwned saveOwned prepareOwned large fsBase caller
      base stop canary)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 51 →
      optionalCpuEngine cpuAfter ⟨e,base+.ofNat offset⟩=
        optionalCpuEngine cpuBefore ⟨e,base+.ofNat offset⟩) :
    OpenPrologueResources cpuAfter callerOwned saveOwned prepareOwned large fsBase caller
      base stop canary := by
  refine { inputs with hSaveCode := ?_, hPrepareCode := ?_ }
  · intro e offset member bytes
    have bound : offset < 51 := by simp at member; omega
    exact (hWindow e offset bound).trans (inputs.hSaveCode e offset member bytes)
  · intro e offset member bytes
    have bound : 24+offset < 51 := by simp at member; omega
    have preserved := hWindow e (24+offset) bound
    have point : optionalCpuEngine cpuAfter ⟨e,(base+24)+.ofNat offset⟩=
        optionalCpuEngine cpuBefore ⟨e,(base+24)+.ofNat offset⟩ := by
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 24 : Int64)=24 by rfl] using preserved
    exact point.trans (inputs.hPrepareCode e offset member bytes)



theorem PrologueRuntimeResources.header_from_elf {World : Type}
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement) (bias : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    (resources : PrologueRuntimeResources callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary)
    (ia ib ic iz oa ob oc oz : UInt8) (initEntry onceControl : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias caller.dmem)
    (hCount : 51 ≤ placement.size)
    (hCode : image.slice placement.fileOffset 51=openPrologueBytes large ia ib ic iz oa ob oc oz)
    (hInitTarget : initEntry=base+13+rel32Offset ia ib ic iz)
    (hOnceTarget : onceControl=base+51+rel32Offset oa ob oc oz)
    (hScalar : ∀ offset, offset < 51 → isScalar (base+.ofNat offset)=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (cpuAfter : MachineState → Option Effects)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 51 →
      optionalCpuEngine cpuAfter ⟨e,base+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,base+.ofNat offset⟩) :
    Eventually (worldWithCpu cpuAfter external)
      (fun t => t.cpu.pc=base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.cpu.data ∧
        t.world=world) ⟨⟨caller,base⟩,world⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 51) :
      Elf.ShimAddress image bias (base+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol offset (by omega)
    simpa only [hBase, Int64.ofNat_add] using h
  let inputs := resources.inputs image bias isScalar isExternal native
    callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary
    ia ib ic iz oa ob oc oz hScope hScalar hExternal hNative
  let changed := inputs.retarget (shimCpu fsBase isScalar isExternal native) cpuAfter
    callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary hWindow
  exact Elf.prologue_from_elf image name symtab symbol load placement bias hSymbol
    cpuAfter callerOwned saveOwned prepareOwned large fsBase caller
    base initEntry onceControl returnPC canary changed hBase hText hCount hCode hInitTarget hOnceTarget external world


theorem OnceRuntimeResources.header_from_elf {World : Type}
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
    (onceRuntime : MachineState → Effects) (hOnceNative : native onceEntry=some onceRuntime)
    (cpuAfter : MachineState → Option Effects)
    (hCallEffect : optionalCpuEngine cpuAfter ⟨d,callPC⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,callPC⟩)
    (hCallbackEffects : ∀ e : MachineData, ∀ offset, offset < 39 →
      optionalCpuEngine cpuAfter ⟨e,base+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,base+.ofNat offset⟩)
    (hRegisterEffects : ∀ e : MachineData, optionalCpuEngine cpuAfter ⟨e,registerEntry⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,registerEntry⟩)
    (hOutside : ∀ state : MachineState, ¬Elf.ShimAddress image bias state.pc →
      cpuAfter state=shimCpu fsBase isScalar isExternal native state) :
    Eventually (worldWithCpu cpuAfter external)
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
  let changed := inputs.retarget (shimCpu fsBase isScalar isExternal native) cpuAfter external world
    owned preserved preResources available runtime d callPC onceEntry base foreachEntry finalizerEntry registerEntry slot
    callbackReturn live (Elf.ShimAddress image bias) hCallEffect hCallbackEffects hRegisterEffects hOutside
  exact changed.complete cpuAfter
    external world owned preserved preResources available runtime d callPC onceEntry
    base foreachEntry finalizerEntry registerEntry slot callbackReturn live (Elf.ShimAddress image bias)

end Mochi.Machine.Mmap
