import MochiMmap.ErrorIOResources
import MochiMmap.ErrorFootprint

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- One live error footprint and sufficient physical resources for its IO return. -/
structure ErrorIOFootprintResources (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (stop heartbeatPC pc : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64) where
  roots : BitVec 64 → Prop
  represented : rep d.dmem d.regs.rbx number path
  stable : ∀ newer : DataMem, rep d.dmem d.regs.rbx number path →
    (∀ p, roots p → newer.get? p=d.dmem.get? p) → rep newer d.regs.rbx number path
  tail : ErrorHeartbeatRuntimeResources (fun p => owned p ∨ roots p) large fsBase d caller stop heartbeatPC pc

/-- The selected physical carrier entails the existing error-footprint interpretation. -/
theorem ErrorIOFootprintResources.to_footprint
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d caller : MachineData)
    (stop heartbeatPC pc : Int64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop)
    (number : UInt32) (path : UInt64)
    (resources : ErrorIOFootprintResources owned large fsBase d caller stop heartbeatPC pc rep number path) :
    ErrorWithFootprint rep (d.regs.rsp.toBitVec-8#64) d.dmem d.regs.rbx number path := by
  exact ⟨resources.roots,resources.represented,resources.stable,
    fun p hp i hi => resources.tail.hStackSeparate p (Or.inr hp) i hi⟩

/-- The chosen error footprint is retained by the actual fetched IO return. -/
theorem ErrorIOFootprintResources.complete_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC pc : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (resources : ErrorIOFootprintResources owned large fsBase d caller stop heartbeatPC pc rep number path)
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
    (hEpilogueCode : image.slice (placement.fileOffset+(argsOffset+36)) 37=openEpilogueBytes large)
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
    (hHeartbeatNative : native resources.tail.heartbeatEntry=some resources.tail.heartbeatRuntime) :
    runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop
      (fun final => IOObjectReturn owned d.dmem caller true d.regs.rbx final ∧
        rep final.data.dmem d.regs.rbx number path) 19 ⟨d,heartbeatPC⟩ := by
  let inputs := resources.tail.from_elf image name symtab symbol load placement bias argsOffset
    isScalar isExternal native (fun p => owned p ∨ resources.roots p) large fsBase d caller stop heartbeatPC pc
    a b c z ha hb hc hz hName hSymbol hBase hHeartbeatBase hBefore hText hCount
    hArgsCode hCallCode hGuardCode hWordsCode hEpilogueCode hHeartbeatCode hTarget hHeartbeatTarget
    hMode hHeartbeatMode hExternal hNative hStop hEntryExternal hEntryNative hHeartbeatExternal hHeartbeatNative
  have hRun := inputs.complete (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (fun p => owned p ∨ resources.roots p) large fsBase d caller stop heartbeatPC
  apply runsWith_post_mono ?_ hRun
  intro final hIO
  exact ⟨hIO.mono (fun p hp => Or.inl hp),
    resources.stable final.data.dmem resources.represented
      (fun p hp => hIO.frame.memory p (Or.inr hp))⟩

end Mochi.Machine.Mmap

