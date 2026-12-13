import MochiMmap.HeartbeatVexResources

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The linked class load and complete success suffix use the original represented IO return. -/
def ClassVexInputs.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias classOffset : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) (slot : Int64)
    (ca cb cc cz : UInt8)
    (hClassBase : pc=Int64.ofNat (bias+placement.virtualAddress+classOffset))
    (hClassCode : image.slice (placement.fileOffset+classOffset) 7=classScalarLoadBytes ca cb cc cz)
    (hClassTarget : slot=pc+7+rel32Offset ca cb cc cz)
    (hClassWord : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (resources : HeartbeatVexRuntimeResources owned fsBase ({d with regs := {d.regs with rbp := classPointer}}) caller classPointer mapped size byte (pc+7) stop)
    (a b c z ea eb ec ez ia ib ic iz ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias ({d with regs := {d.regs with rbp := classPointer}}).dmem)
    (hTextOwned : ∀ index, index < placement.textSize → owned (BitVec.ofNat 64 (bias+placement.textAddress+index)))
    (hCount : (classOffset+7)+213 ≤ placement.size)
    (hCallCode : image.slice (placement.fileOffset+(classOffset+7)) 5=[0xe8,a,b,c,z])
    (hArgsCode : image.slice (placement.fileOffset+(((classOffset+7)+5)+0)) 5=objectAllocArgsBytes true)
    (hExternalCallCode : image.slice (placement.fileOffset+(((classOffset+7)+5)+5)) 5=[0xe8,ea,eb,ec,ez])
    (hGuardCode : image.slice (placement.fileOffset+(((classOffset+7)+5)+10)) 12=externalAllocGuardBytes false)
    (hWrapCode : image.slice (placement.fileOffset+(((classOffset+7)+5)+22)) 29=externalVexWrapBytes)
    (hIOArgsCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+0)) 5=objectAllocArgsBytes false)
    (hIOCallCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+5)) 5=[0xe8,ia,ib,ic,iz])
    (hIOGuardCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+10)) 9=ioAllocGuardBytes false)
    (hIOWordsCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+19)) 17=ioResultWordsBytes false)
    (hIOJumpCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+36)) 2=ioSuccessJumpBytes false)
    (hIOEpilogueCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)+(19+(if false then 94 else 96)))) 37=openEpilogueBytes false)
    (hIOHeartbeatCode : image.slice (placement.fileOffset+((((classOffset+7)+5)+56)-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.entry=(pc+7)+5+rel32Offset a b c z)
    (hExternalTarget : ∀ e frame live, (resources.contexts e frame live).entry=((pc+7)+5)+5+5+rel32Offset ea eb ec ez)
    (hIOTarget : ∀ e frame live after ready,
      ((resources.contexts e frame live).contexts after ready).entry=(((pc+7)+5)+56)+5+5+rel32Offset ia ib ic iz)
    (hIOHeartbeatTarget : ∀ e frame live after ready,
      ((resources.contexts e frame live).contexts after ready).heartbeatEntry=(((pc+7)+5)+51)+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 220 → isScalar (pc+.ofNat offset)=false)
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
    ClassVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned fsBase
      d caller classPointer mapped size byte pc stop := by
  have hLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias classOffset
    7 d.dmem hSymbol hText (by omega)
  have hBytes : BytesAt d.dmem pc.toBitVec (classScalarLoadBytes ca cb cc cz) := by
    simpa only [hClassBase,Int64.toBitVec_ofNat',hClassCode] using hLoaded
  have hScope : Elf.ShimAddress image bias pc := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol classOffset (by omega)
    simpa only [hClassBase] using h
  have hModeStart : isScalar pc=false := by
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hMode 0 (by decide)
  have hFirst : d.dmem.get? pc.toBitVec=some 0x48 := by
    simpa [classScalarLoadBytes] using hBytes 0 (by simp [classScalarLoadBytes])
  refine {
    slot := slot
    a := ca
    b := cb
    c := cc
    z := cz
    code := ?_
    bytes := hBytes
    target := hClassTarget
    distinct := ?_
    globalWord := hClassWord
    heartbeat := ?_
  }
  · rw [shimCpu_mixed fsBase isScalar isExternal native _ hModeStart (hExternal _ hScope) (hNative _ hScope)]
    exact (stepConstructorStoreUsing_nonprefix (fetchG fsBase) ⟨d,pc⟩ 0x48 hFirst (by decide)).symm
  · intro hEqual
    exact hStop (hEqual ▸ hScope)
  · have hHeartbeatBase : pc+7=Int64.ofNat (bias+placement.virtualAddress+(classOffset+7)) := by
      simp only [hClassBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    apply HeartbeatVexRuntimeResources.from_elf image name symtab symbol load placement bias (classOffset+7)
      isScalar isExternal native owned fsBase {d with regs := {d.regs with rbp := classPointer}} caller
      classPointer mapped size byte (pc+7) stop resources a b c z ea eb ec ez ia ib ic iz ha hb hc hz
      hName hSymbol hHeartbeatBase hText hTextOwned hCount hCallCode hArgsCode hExternalCallCode hGuardCode hWrapCode
      hIOArgsCode hIOCallCode hIOGuardCode hIOWordsCode hIOJumpCode hIOEpilogueCode hIOHeartbeatCode
      hTarget hExternalTarget hIOTarget hIOHeartbeatTarget _ hExternal hNative hStop hEntryExternal hEntryNative
      hExternalExternal hExternalNative hIOExternal hIONative hIOHeartbeatExternal hIOHeartbeatNative
    intro offset hOffset
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 7 : Int64)=7 by rfl] using
      hMode (7+offset) (by omega)

end Mochi.Machine.Mmap

