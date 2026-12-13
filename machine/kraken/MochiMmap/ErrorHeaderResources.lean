import MochiMmap.ErrorHeaderInputs
import MochiMmap.ErrorFootprintResources
import MochiMmap.HeaderScope

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- Physical allocation, stack and TLS resources yield the original error inputs in the composed CPU. -/
def ErrorHeartbeatRuntimeResources.header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC pc : Int64)
    (resources : ErrorHeartbeatRuntimeResources owned false fsBase d caller stop heartbeatPC pc)
    (a b c z ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hHeartbeatBase : heartbeatPC=Int64.ofNat (bias+placement.virtualAddress+(argsOffset-5)))
    (hBefore : 5 ≤ argsOffset)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+73 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+(argsOffset+0)) 5=objectAllocArgsBytes false)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+5)) 5=[0xe8,a,b,c,z])
    (hGuardCode : image.slice (placement.fileOffset+(argsOffset+10)) 9=errorAllocGuardBytes)
    (hWordsCode : image.slice (placement.fileOffset+(argsOffset+19)) 17=ioResultWordsBytes true)
    (hEpilogueCode : image.slice (placement.fileOffset+(argsOffset+36)) 37=openEpilogueBytes false)
    (hHeartbeatCode : image.slice (placement.fileOffset+(argsOffset-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.entry=pc+5+5+rel32Offset a b c z)
    (hHeartbeatTarget : resources.heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 73 → isScalar (pc+.ofNat offset)=false)
    (hHeartbeatMode : isScalar heartbeatPC=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (hHeartbeatExternal : isExternal resources.heartbeatEntry=false)
    (hHeartbeatNative : native resources.heartbeatEntry=some resources.heartbeatRuntime)
    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hArgsClose : pc=headerCopyClose false headerBase+154)
    (hHeartbeatClose : heartbeatPC=headerCopyClose false headerBase+149) :
    ErrorHeartbeatInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) owned false fsBase d caller stop heartbeatPC := by
  let inputs := resources.from_elf image name symtab symbol load placement bias argsOffset
    isScalar isExternal native owned false fsBase d caller stop heartbeatPC pc
    a b c z ha hb hc hz hName hSymbol hBase hHeartbeatBase hBefore hText hCount
    hArgsCode hCallCode hGuardCode hWordsCode hEpilogueCode hHeartbeatCode hTarget hHeartbeatTarget
    hMode hHeartbeatMode hExternal hNative hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative
  refine inputs.with_header_dispatch fsBase isScalar isExternal native headerBase
    owned false d caller stop heartbeatPC hArgsClose hHeartbeatClose ?_ ?_ ?_
  · change native resources.entry ≠ none
    rw [hEntryNative]; simp
  · change native resources.heartbeatEntry ≠ none
    rw [hHeartbeatNative]; simp
  · intro state present
    exact headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative state present

theorem ErrorIOFootprintResources.complete_header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC pc : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (resources : ErrorIOFootprintResources owned false fsBase d caller stop heartbeatPC pc rep number path)
    (a b c z ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hHeartbeatBase : heartbeatPC=Int64.ofNat (bias+placement.virtualAddress+(argsOffset-5)))
    (hBefore : 5 ≤ argsOffset)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+73 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+(argsOffset+0)) 5=objectAllocArgsBytes false)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+5)) 5=[0xe8,a,b,c,z])
    (hGuardCode : image.slice (placement.fileOffset+(argsOffset+10)) 9=errorAllocGuardBytes)
    (hWordsCode : image.slice (placement.fileOffset+(argsOffset+19)) 17=ioResultWordsBytes true)
    (hEpilogueCode : image.slice (placement.fileOffset+(argsOffset+36)) 37=openEpilogueBytes false)
    (hHeartbeatCode : image.slice (placement.fileOffset+(argsOffset-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.tail.entry=pc+5+5+rel32Offset a b c z)
    (hHeartbeatTarget : resources.tail.heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 73 → isScalar (pc+.ofNat offset)=false)
    (hHeartbeatMode : isScalar heartbeatPC=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.tail.entry=false)
    (hEntryNative : native resources.tail.entry=some resources.tail.runtime)
    (hHeartbeatExternal : isExternal resources.tail.heartbeatEntry=false)
    (hHeartbeatNative : native resources.tail.heartbeatEntry=some resources.tail.heartbeatRuntime)
    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hArgsClose : pc=headerCopyClose false headerBase+154)
    (hHeartbeatClose : heartbeatPC=headerCopyClose false headerBase+149) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop
      (fun final => IOObjectReturn owned d.dmem caller true d.regs.rbx final ∧
        rep final.data.dmem d.regs.rbx number path) 19 ⟨d,heartbeatPC⟩ := by
  let inputs := resources.tail.header_from_elf image name symtab symbol load placement bias argsOffset
    isScalar isExternal native (fun p => owned p ∨ resources.roots p) fsBase d caller stop heartbeatPC pc
    a b c z ha hb hc hz hName hSymbol hBase hHeartbeatBase hBefore hText hCount
    hArgsCode hCallCode hGuardCode hWordsCode hEpilogueCode hHeartbeatCode hTarget hHeartbeatTarget
    hMode hHeartbeatMode hExternal hNative hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative
    headerBase dispatchOffset hHeaderBase hHeaderCount hArgsClose hHeartbeatClose
  have hRun := inputs.complete (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
    (fun p => owned p ∨ resources.roots p) false fsBase d caller stop heartbeatPC
  apply runsWith_post_mono ?_ hRun
  intro final hIO
  exact ⟨hIO.mono (fun p hp => Or.inl hp),
    resources.stable final.data.dmem resources.represented
      (fun p hp => hIO.frame.memory p (Or.inr hp))⟩

end Mochi.Machine.Mmap

