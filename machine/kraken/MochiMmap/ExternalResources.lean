import MochiMmap.ExternalEngine
import MochiMmap.IOResources
import MochiMmap.ElfConstructorEntry

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Native external allocation and physical IO continuations for the fetched VEX suffix. -/
structure ExternalVexRuntimeResources
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  available : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  oldCallSlot : Int
  hGuardOwned : ∀ i, i < (externalAllocGuardBytes false).length →
            owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
            p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  hsEntry : entry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot
  havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5))
  halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract owned available entry runtime
  hWrapOwned : ∀ i, i < 29 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i)
  hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int)
  hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int)
  hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
            Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int)
  hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
            Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int)
  hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i)
  hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)
  contexts : ∀ e : MachineData,
      ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishRuntimeResources owned false fsBase d e caller
        classPointer d.regs.r13 mapped size byte stop (pc+51) (pc+56)

/-- Both allocation and wrapping windows and the complete IO tail come from the ELF. -/
def ExternalVexRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (resources : ExternalVexRuntimeResources owned fsBase d caller classPointer mapped size byte pc stop)
    (a b c z ia ib ic iz ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hTextOwned : ∀ index, index < placement.textSize → owned (BitVec.ofNat 64 (bias+placement.textAddress+index)))
    (hCount : argsOffset+208 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+(argsOffset+0)) 5=objectAllocArgsBytes true)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+5)) 5=[0xe8,a,b,c,z])
    (hGuardCode : image.slice (placement.fileOffset+(argsOffset+10)) 12=externalAllocGuardBytes false)
    (hWrapCode : image.slice (placement.fileOffset+(argsOffset+22)) 29=externalVexWrapBytes)
    (hIOArgsCode : image.slice (placement.fileOffset+((argsOffset+56)+0)) 5=objectAllocArgsBytes false)
    (hIOCallCode : image.slice (placement.fileOffset+((argsOffset+56)+5)) 5=[0xe8,ia,ib,ic,iz])
    (hIOGuardCode : image.slice (placement.fileOffset+((argsOffset+56)+10)) 9=ioAllocGuardBytes false)
    (hIOWordsCode : image.slice (placement.fileOffset+((argsOffset+56)+19)) 17=ioResultWordsBytes false)
    (hIOJumpCode : image.slice (placement.fileOffset+((argsOffset+56)+36)) 2=ioSuccessJumpBytes false)
    (hIOEpilogueCode : image.slice (placement.fileOffset+((argsOffset+56)+(19+(if false then 94 else 96)))) 37=openEpilogueBytes false)
    (hIOHeartbeatCode : image.slice (placement.fileOffset+((argsOffset+56)-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.entry=pc+5+5+rel32Offset a b c z)
    (hIOTarget : ∀ e hReady, (resources.contexts e hReady).entry=(pc+56)+5+5+rel32Offset ia ib ic iz)
    (hIOHeartbeatTarget : ∀ e hReady, (resources.contexts e hReady).heartbeatEntry=(pc+51)+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 208 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (hIOExternal : ∀ e hReady, isExternal (resources.contexts e hReady).entry=false)
    (hIONative : ∀ e hReady, native (resources.contexts e hReady).entry=some (resources.contexts e hReady).runtime)
    (hIOHeartbeatExternal : ∀ e hReady, isExternal (resources.contexts e hReady).heartbeatEntry=false)
    (hIOHeartbeatNative : ∀ e hReady, native (resources.contexts e hReady).heartbeatEntry=some (resources.contexts e hReady).heartbeatRuntime) :
    ExternalVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned fsBase
      d caller classPointer mapped size byte pc stop := by
  have hScope (offset : Nat) (hOffset : offset < 208) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 208) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hAt (e : MachineData) (point : Int64) (offset : Nat) (hPoint : point=pc+.ofNat offset)
      (hOffset : offset < 208) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,point⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,point⟩ := by
    rw [hPoint]
    exact hEngine e offset hOffset
  have hOutside (point : Int64) (offset : Nat) (hPoint : point=pc+.ofNat offset)
      (hOffset : offset < 208) : point ≠ stop := by
    intro hEqual
    exact hStop (hEqual ▸ hPoint.symm ▸ hScope offset hOffset)
  have hWindow (offset length : Nat) (bytes : List UInt8)
      (hWindowCount : argsOffset+offset+length ≤ placement.size)
      (hWindowCode : image.slice (placement.fileOffset+(argsOffset+offset)) length=bytes) :
      BytesAt d.dmem (pc+.ofNat offset).toBitVec bytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+offset)
      length d.dmem hSymbol hText hWindowCount
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,hWindowCode] using h
  have hArgsBytes : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true) := by
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hWindow 0 5 _ (by omega) hArgsCode
  have hCallBytes : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z] := hWindow 5 5 _ (by omega) hCallCode
  refine {
    available := resources.available
    runtime := resources.runtime
    entry := resources.entry
    a := a
    b := b
    c := c
    z := z
    oldCallSlot := resources.oldCallSlot
    hargs := ?_
    hcall := ?_
    hruntime := ?_
    hguard := ?_
    hcArgs := hArgsBytes
    hcCall := hCallBytes
    hcGuard := ?_
    hGuardOwned := resources.hGuardOwned
    hStackSeparate := resources.hStackSeparate
    ht := hTarget
    hsArgs := ?_
    hsCall := ?_
    hsEntry := resources.hsEntry
    hsGuard := ?_
    hslot := resources.hslot
    havailable := resources.havailable
    halign := resources.halign
    hcontract := resources.hcontract
    hwrap := ?_
    hcWrap := ?_
    hWrapOwned := resources.hWrapOwned
    hsWrap := ?_
    hSize := resources.hSize
    hPointer := resources.hPointer
    hHeader := resources.hHeader
    hPayload := resources.hPayload
    hNativeOwned := resources.hNativeOwned
    hPayloadOwned := resources.hPayloadOwned
    contexts := ?_
  }
  · rw [hAt d pc 0 (by simp) (by decide)]
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      object_args_constructor_engine (fetchG fsBase) true d pc 0 hArgsBytes (by decide)
  · rw [hAt (objectAllocArgsData true d) (pc+5) 5 (by rfl) (by decide)]
    apply constructor_call fsBase
    simpa [objectAllocArgsData] using hCallBytes 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro e offset hOffset hBytes
    rw [hAt e ((pc+5+5)+.ofNat offset) (10+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide])
      (by simp at hOffset; omega)]
    exact external_guard_constructor_engine (fetchG fsBase) false e (pc+5+5) offset hBytes hOffset
  · simpa only [Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide] using hWindow 10 12 _ (by omega) hGuardCode
  · exact hOutside pc 0 (by simp) (by decide)
  · exact hOutside (pc+5) 5 (by rfl) (by decide)
  · intro offset hOffset
    exact hOutside ((pc+5+5)+.ofNat offset) (10+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide])
      (by simp at hOffset; omega)
  · intro e offset hOffset hBytes
    rw [hAt e ((pc+22)+.ofNat offset) (22+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 22 : Int64)=22 by rfl])
      (by simp at hOffset; omega)]
    exact external_wrap_constructor_engine (fetchG fsBase) e (pc+22) offset hBytes hOffset
  · exact hWindow 22 29 _ (by omega) hWrapCode
  · intro offset hOffset
    exact hOutside ((pc+22)+.ofNat offset) (22+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 22 : Int64)=22 by rfl])
      (by simp at hOffset; omega)
  · intro e hReady
    have hCurrentText := Elf.TextLoaded.frame image placement.textOffset placement.textAddress placement.textSize bias
      owned d.dmem e.dmem hText hTextOwned hReady.frame.memory
    have hIOBase : pc+56=Int64.ofNat (bias+placement.virtualAddress+(argsOffset+56)) := by
      simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    have hHeartbeatBase : pc+51=Int64.ofNat (bias+placement.virtualAddress+((argsOffset+56)-5)) := by
      rw [show (argsOffset+56)-5=argsOffset+51 by omega]
      simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    apply IOFinishRuntimeResources.from_elf image name symtab symbol load placement bias (argsOffset+56)
      isScalar isExternal native owned false fsBase d e caller classPointer d.regs.r13 mapped size byte stop (pc+51) (pc+56)
      (resources.contexts e hReady) ia ib ic iz ha hb hc hz hName hSymbol hIOBase hHeartbeatBase
      (by omega) hCurrentText (by simp; omega)
      hIOArgsCode hIOCallCode hIOGuardCode hIOWordsCode hIOJumpCode hIOEpilogueCode hIOHeartbeatCode
      (hIOTarget e hReady) (hIOHeartbeatTarget e hReady) _ _ hExternal hNative hStop
      (hIOExternal e hReady) (hIONative e hReady) (hIOHeartbeatExternal e hReady) (hIOHeartbeatNative e hReady)
    · intro offset hOffset
      have hSmall : offset < 152 := by simpa using hOffset
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 56 : Int64)=56 by rfl] using
        hMode (56+offset) (by omega)
    · simpa only [show (Int64.ofNat 51 : Int64)=51 by rfl] using hMode 51 (by decide)

end Mochi.Machine.Mmap

