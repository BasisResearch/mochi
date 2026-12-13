import MochiMmap.ExternalResources
import MochiMmap.ClassIOSuccess
import MochiMmap.ElfConstructorEntry

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical first-heartbeat resources and represented external-allocation continuations. -/
structure HeartbeatVexRuntimeResources
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  entry : Int64
  oldCall : Int
  live : MachineData → Prop
  available : MachineData → Prop
  runtime : MachineState → Effects
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData d (pc+5))
  aligned : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  contract : HeartbeatContract owned live available entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    ExternalVexRuntimeResources owned fsBase e caller classPointer mapped size byte (pc+5) stop

/-- The first heartbeat and every later allocation/wrapping/IO instruction are fetched. -/
def HeartbeatVexRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias callOffset : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (resources : HeartbeatVexRuntimeResources owned fsBase d caller classPointer mapped size byte pc stop)
    (a b c z ea eb ec ez ia ib ic iz ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+callOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hTextOwned : ∀ index, index < placement.textSize → owned (BitVec.ofNat 64 (bias+placement.textAddress+index)))
    (hCount : callOffset+213 ≤ placement.size)
    (hCallCode : image.slice (placement.fileOffset+callOffset) 5=[0xe8,a,b,c,z])
    (hArgsCode : image.slice (placement.fileOffset+((callOffset+5)+0)) 5=objectAllocArgsBytes true)
    (hExternalCallCode : image.slice (placement.fileOffset+((callOffset+5)+5)) 5=[0xe8,ea,eb,ec,ez])
    (hGuardCode : image.slice (placement.fileOffset+((callOffset+5)+10)) 12=externalAllocGuardBytes false)
    (hWrapCode : image.slice (placement.fileOffset+((callOffset+5)+22)) 29=externalVexWrapBytes)
    (hIOArgsCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+0)) 5=objectAllocArgsBytes false)
    (hIOCallCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+5)) 5=[0xe8,ia,ib,ic,iz])
    (hIOGuardCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+10)) 9=ioAllocGuardBytes false)
    (hIOWordsCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+19)) 17=ioResultWordsBytes false)
    (hIOJumpCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+36)) 2=ioSuccessJumpBytes false)
    (hIOEpilogueCode : image.slice (placement.fileOffset+(((callOffset+5)+56)+(19+(if false then 94 else 96)))) 37=openEpilogueBytes false)
    (hIOHeartbeatCode : image.slice (placement.fileOffset+(((callOffset+5)+56)-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.entry=pc+5+rel32Offset a b c z)
    (hExternalTarget : ∀ e frame live, (resources.contexts e frame live).entry=(pc+5)+5+5+rel32Offset ea eb ec ez)
    (hIOTarget : ∀ e frame live after ready,
      ((resources.contexts e frame live).contexts after ready).entry=((pc+5)+56)+5+5+rel32Offset ia ib ic iz)
    (hIOHeartbeatTarget : ∀ e frame live after ready,
      ((resources.contexts e frame live).contexts after ready).heartbeatEntry=((pc+5)+51)+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 213 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (hExternalExternal : ∀ e frame live, isExternal (resources.contexts e frame live).entry=false)
    (hExternalNative : ∀ e frame live, native (resources.contexts e frame live).entry=some (resources.contexts e frame live).runtime)
    (hIOExternal : ∀ e frame live after ready, isExternal ((resources.contexts e frame live).contexts after ready).entry=false)
    (hIONative : ∀ e frame live after ready,
      native ((resources.contexts e frame live).contexts after ready).entry=some ((resources.contexts e frame live).contexts after ready).runtime)
    (hIOHeartbeatExternal : ∀ e frame live after ready, isExternal ((resources.contexts e frame live).contexts after ready).heartbeatEntry=false)
    (hIOHeartbeatNative : ∀ e frame live after ready,
      native ((resources.contexts e frame live).contexts after ready).heartbeatEntry=some ((resources.contexts e frame live).contexts after ready).heartbeatRuntime) :
    HeartbeatVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned fsBase
      d caller classPointer mapped size byte pc stop := by
  have hLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias callOffset
    5 d.dmem hSymbol hText (by omega)
  have hBytes : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z] := by
    simpa only [hBase,Int64.toBitVec_ofNat',hCallCode] using hLoaded
  have hScope : Elf.ShimAddress image bias pc := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol callOffset (by omega)
    simpa only [hBase] using h
  have hModeStart : isScalar pc=false := by
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hMode 0 (by decide)
  refine {
    entry := resources.entry
    a := a
    b := b
    c := c
    z := z
    oldCall := resources.oldCall
    live := resources.live
    available := resources.available
    runtime := resources.runtime
    code := ?_
    runtimeCode := ?_
    bytes := hBytes
    target := hTarget
    callDistinct := ?_
    entryDistinct := resources.entryDistinct
    slot := resources.slot
    ready := resources.ready
    aligned := resources.aligned
    contract := resources.contract
    separate := resources.separate
    contexts := ?_
  }
  · rw [shimCpu_mixed fsBase isScalar isExternal native _ hModeStart (hExternal _ hScope) (hNative _ hScope)]
    apply constructor_call fsBase
    simpa using hBytes 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro hEqual
    exact hStop (hEqual ▸ hScope)
  · intro e frame live
    have hCurrentText := Elf.TextLoaded.frame image placement.textOffset placement.textAddress placement.textSize bias
      owned d.dmem e.dmem hText hTextOwned frame.memory
    have hNextBase : pc+5=Int64.ofNat (bias+placement.virtualAddress+(callOffset+5)) := by
      simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    apply ExternalVexRuntimeResources.from_elf image name symtab symbol load placement bias (callOffset+5)
      isScalar isExternal native owned fsBase e caller classPointer mapped size byte (pc+5) stop
      (resources.contexts e frame live) ea eb ec ez ia ib ic iz ha hb hc hz hName hSymbol hNextBase
      hCurrentText hTextOwned (by omega) hArgsCode hExternalCallCode hGuardCode hWrapCode
      hIOArgsCode hIOCallCode hIOGuardCode hIOWordsCode hIOJumpCode hIOEpilogueCode hIOHeartbeatCode
      (hExternalTarget e frame live) (hIOTarget e frame live) (hIOHeartbeatTarget e frame live) _ hExternal hNative hStop
      (hExternalExternal e frame live) (hExternalNative e frame live) (hIOExternal e frame live) (hIONative e frame live)
      (hIOHeartbeatExternal e frame live) (hIOHeartbeatNative e frame live)
    intro offset hOffset
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 5 : Int64)=5 by rfl] using
      hMode (5+offset) (by omega)

end Mochi.Machine.Mmap

