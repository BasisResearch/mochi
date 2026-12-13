import MochiMmap.ClassVexResources
import MochiMmap.CloseIOSuccess

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical descriptor closure and class/heartbeat resources for successful return. -/
structure CloseVexRuntimeResources
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc classSlot stop : Int64) where
  available : MachineData → Prop
  live : MachineData → Prop
  fd : UInt32
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData (closeArgsData d) ((pc+2)+5))
  aligned : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8
  descriptor : d.regs.rbx.toUInt32=fd
  contract : LibcCloseContract owned available live fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  classOwned : ∀ i, i < 8 → owned (classSlot.toBitVec+BitVec.ofNat 64 i)
  classWord : Mem.loadInt d.dmem classSlot.toBitVec 8=some (classPointer.toNat : Int)
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    HeartbeatVexRuntimeResources owned fsBase {e with regs := {e.regs with rbp := classPointer}} caller
      classPointer mapped size byte ((pc+7)+7) stop

/-- The descriptor close and all remaining successful constructor instructions are fetched. -/
def CloseVexRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias closeOffset : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) (slot : Int64)
    (resources : CloseVexRuntimeResources owned fsBase d caller classPointer mapped size byte pc slot stop)
    (na nb nc nz : UInt8)
    (hCloseBase : pc=Int64.ofNat (bias+placement.virtualAddress+closeOffset))
    (hCloseArgsCode : image.slice (placement.fileOffset+closeOffset) 2=closeArgsBytes)
    (hCloseCallCode : image.slice (placement.fileOffset+(closeOffset+2)) 5=[0xe8,na,nb,nc,nz])
    (hCloseTarget : resources.entry=(pc+2)+5+rel32Offset na nb nc nz)
    (hCloseEntryExternal : isExternal resources.entry=false)
    (hCloseEntryNative : native resources.entry=some resources.runtime)
    (ca cb cc cz : UInt8)
    (hClassCode : image.slice (placement.fileOffset+(closeOffset+7)) 7=classScalarLoadBytes ca cb cc cz)
    (hClassTarget : slot=(pc+7)+7+rel32Offset ca cb cc cz)
    (a b c z ea eb ec ez ia ib ic iz ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hTextOwned : ∀ index, index < placement.textSize → owned (BitVec.ofNat 64 (bias+placement.textAddress+index)))
    (hCount : ((closeOffset+7)+7)+213 ≤ placement.size)
    (hCallCode : image.slice (placement.fileOffset+((closeOffset+7)+7)) 5=[0xe8,a,b,c,z])
    (hArgsCode : image.slice (placement.fileOffset+((((closeOffset+7)+7)+5)+0)) 5=objectAllocArgsBytes true)
    (hExternalCallCode : image.slice (placement.fileOffset+((((closeOffset+7)+7)+5)+5)) 5=[0xe8,ea,eb,ec,ez])
    (hGuardCode : image.slice (placement.fileOffset+((((closeOffset+7)+7)+5)+10)) 12=externalAllocGuardBytes false)
    (hWrapCode : image.slice (placement.fileOffset+((((closeOffset+7)+7)+5)+22)) 29=externalVexWrapBytes)
    (hIOArgsCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+0)) 5=objectAllocArgsBytes false)
    (hIOCallCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+5)) 5=[0xe8,ia,ib,ic,iz])
    (hIOGuardCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+10)) 9=ioAllocGuardBytes false)
    (hIOWordsCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+19)) 17=ioResultWordsBytes false)
    (hIOJumpCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+36)) 2=ioSuccessJumpBytes false)
    (hIOEpilogueCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)+(19+(if false then 94 else 96)))) 37=openEpilogueBytes false)
    (hIOHeartbeatCode : image.slice (placement.fileOffset+(((((closeOffset+7)+7)+5)+56)-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : ∀ afterClose closeFrame closeLive, (resources.contexts afterClose closeFrame closeLive).entry=((pc+7)+7)+5+rel32Offset a b c z)
    (hExternalTarget : ∀ afterClose closeFrame closeLive, ∀ e frame live, ((resources.contexts afterClose closeFrame closeLive).contexts e frame live).entry=(((pc+7)+7)+5)+5+5+rel32Offset ea eb ec ez)
    (hIOTarget : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready,
      (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).entry=((((pc+7)+7)+5)+56)+5+5+rel32Offset ia ib ic iz)
    (hIOHeartbeatTarget : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready,
      (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).heartbeatEntry=((((pc+7)+7)+5)+51)+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 227 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : ∀ afterClose closeFrame closeLive, isExternal (resources.contexts afterClose closeFrame closeLive).entry=false)
    (hEntryNative : ∀ afterClose closeFrame closeLive, native (resources.contexts afterClose closeFrame closeLive).entry=some (resources.contexts afterClose closeFrame closeLive).runtime)
    (hExternalExternal : ∀ afterClose closeFrame closeLive, ∀ e frame live, isExternal ((resources.contexts afterClose closeFrame closeLive).contexts e frame live).entry=false)
    (hExternalNative : ∀ afterClose closeFrame closeLive, ∀ e frame live, native ((resources.contexts afterClose closeFrame closeLive).contexts e frame live).entry=some ((resources.contexts afterClose closeFrame closeLive).contexts e frame live).runtime)
    (hIOExternal : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready, isExternal (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).entry=false)
    (hIONative : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready,
      native (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).entry=some (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).runtime)
    (hIOHeartbeatExternal : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready, isExternal (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).heartbeatEntry=false)
    (hIOHeartbeatNative : ∀ afterClose closeFrame closeLive, ∀ e frame live after ready,
      native (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).heartbeatEntry=some (((resources.contexts afterClose closeFrame closeLive).contexts e frame live).contexts after ready).heartbeatRuntime) :
    CloseVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned fsBase
      d caller classPointer mapped size byte pc stop := by
  have hScope (offset : Nat) (hOffset : offset < 227) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (closeOffset+offset) (by omega)
    simpa only [hCloseBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 227) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hArgsLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias closeOffset
    2 d.dmem hSymbol hText (by omega)
  have hCallLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (closeOffset+2)
    5 d.dmem hSymbol hText (by omega)
  have hArgsBytes : BytesAt d.dmem pc.toBitVec closeArgsBytes := by
    simpa only [hCloseBase,Int64.toBitVec_ofNat',hCloseArgsCode] using hArgsLoaded
  have hCallBytes : BytesAt d.dmem (pc+2).toBitVec [0xe8,na,nb,nc,nz] := by
    simpa only [hCloseBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show (Int64.toBitVec 2)=2#64 by rfl,hCloseCallCode] using hCallLoaded
  refine {
    available := resources.available
    live := resources.live
    fd := resources.fd
    runtime := resources.runtime
    entry := resources.entry
    a := na
    b := nb
    c := nc
    z := nz
    oldCall := resources.oldCall
    argsCode := ?_
    callCode := ?_
    runtimeCode := ?_
    argsBytes := hArgsBytes
    callBytes := hCallBytes
    target := hCloseTarget
    argsDistinct := ?_
    callDistinct := ?_
    entryDistinct := resources.entryDistinct
    slot := resources.slot
    ready := resources.ready
    aligned := resources.aligned
    descriptor := resources.descriptor
    contract := resources.contract
    separate := resources.separate
    contexts := ?_
  }
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) d pc closeArgsBytes 0 hArgsBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (closeArgsData d) 2 (by decide)
    rw [show (Int64.ofNat 2 : Int64)=2 by rfl] at h
    rw [h]
    apply constructor_call fsBase
    simpa [closeArgsData] using hCallBytes 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hCloseEntryExternal hCloseEntryNative
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 2 (by decide)
    rw [show (Int64.ofNat 2 : Int64)=2 by rfl] at h
    exact hStop (hEqual ▸ h)
  · intro afterClose closeFrame closeLive
    have hCurrentText := Elf.TextLoaded.frame image placement.textOffset placement.textAddress placement.textSize bias
      owned d.dmem afterClose.dmem hText hTextOwned closeFrame.memory
    have hCurrentWord : Mem.loadInt afterClose.dmem slot.toBitVec 8=some (classPointer.toNat : Int) :=
      (Mem.loadInt_congr (fun i hi => closeFrame.memory _ (resources.classOwned i hi))).trans resources.classWord
    have hClassBase : pc+7=Int64.ofNat (bias+placement.virtualAddress+(closeOffset+7)) := by
      simp only [hCloseBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    apply ClassVexInputs.from_elf image name symtab symbol load placement bias (closeOffset+7)
      isScalar isExternal native owned fsBase afterClose caller classPointer mapped size byte (pc+7) stop slot
      ca cb cc cz hClassBase hClassCode hClassTarget hCurrentWord (resources.contexts afterClose closeFrame closeLive)
      a b c z ea eb ec ez ia ib ic iz ha hb hc hz hName hSymbol hCurrentText hTextOwned hCount
      hCallCode hArgsCode hExternalCallCode hGuardCode hWrapCode hIOArgsCode hIOCallCode hIOGuardCode
      hIOWordsCode hIOJumpCode hIOEpilogueCode hIOHeartbeatCode
      (hTarget afterClose closeFrame closeLive) (hExternalTarget afterClose closeFrame closeLive)
      (hIOTarget afterClose closeFrame closeLive) (hIOHeartbeatTarget afterClose closeFrame closeLive) _ hExternal hNative hStop
      (hEntryExternal afterClose closeFrame closeLive) (hEntryNative afterClose closeFrame closeLive)
      (hExternalExternal afterClose closeFrame closeLive) (hExternalNative afterClose closeFrame closeLive)
      (hIOExternal afterClose closeFrame closeLive) (hIONative afterClose closeFrame closeLive)
      (hIOHeartbeatExternal afterClose closeFrame closeLive) (hIOHeartbeatNative afterClose closeFrame closeLive)
    intro offset hOffset
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 7 : Int64)=7 by rfl] using
      hMode (7+offset) (by omega)

end Mochi.Machine.Mmap

