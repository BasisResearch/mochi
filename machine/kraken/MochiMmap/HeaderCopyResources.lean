import MochiMmap.HeaderSelectors
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical mapped bytes and writable header storage for every positive bounded copy. -/
structure HeaderCopyRuntimeResources (owned : BitVec 64 → Prop) (large : Bool)
    (d : MachineData) (pc : Int64) (byte : Nat → UInt8) where
  hQwordsOwned : ∀ i, i < 57 → owned ((mapHeaderDispatchTarget large pc).toBitVec+BitVec.ofNat 64 i)
  hDwordsOwned : ∀ i, i < 24 → owned ((mapHeaderFourTarget large (pc+10)).toBitVec+BitVec.ofNat 64 i)
  hTinyOwned : ∀ i, i < 37 → owned ((mapHeaderNonzeroTarget large (pc+20)).toBitVec+BitVec.ofNat 64 i)
  hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i)
  hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i
  hlo : 1 ≤ d.regs.r12.toNat
  hhi : d.regs.r12.toNat ≤ 16
  hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int)
  hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- Whole ELF placement and existing header decoders determine all header-copy C steps. -/
theorem HeaderCopyRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset qwordsOffset dwordsOffset tinyOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc stop : Int64) (byte : Nat → UInt8)
    (resources : HeaderCopyRuntimeResources owned large d pc byte)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hQwordsBase : mapHeaderDispatchTarget large pc=Int64.ofNat (bias+placement.virtualAddress+qwordsOffset))
    (hDwordsBase : mapHeaderFourTarget large (pc+10)=Int64.ofNat (bias+placement.virtualAddress+dwordsOffset))
    (hTinyBase : mapHeaderNonzeroTarget large (pc+20)=Int64.ofNat (bias+placement.virtualAddress+tinyOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hDispatchCount : dispatchOffset+29 ≤ placement.size)
    (hQwordsCount : qwordsOffset+57 ≤ placement.size)
    (hDwordsCount : dwordsOffset+24 ≤ placement.size)
    (hTinyCount : tinyOffset+37 ≤ placement.size)
    (hDispatchCode : image.slice (placement.fileOffset+dispatchOffset) 29=headerDispatchBytes large)
    (hQwordsCode : image.slice (placement.fileOffset+qwordsOffset) 57=mapHeaderBulkBytes large)
    (hDwordsCode : image.slice (placement.fileOffset+dwordsOffset) 24=mapHeaderSmallBytes large)
    (hTinyCode : image.slice (placement.fileOffset+tinyOffset) 37=mapHeaderTinyBytes large)
    (hStopDispatch : ∀ offset, offset < 29 → pc+.ofNat offset ≠ stop)
    (hStopQwords : ∀ offset, offset < 57 → mapHeaderDispatchTarget large pc+.ofNat offset ≠ stop)
    (hStopDwords : ∀ offset, offset < 24 → mapHeaderFourTarget large (pc+10)+.ofNat offset ≠ stop)
    (hStopTiny : ∀ offset, offset < 37 → mapHeaderNonzeroTarget large (pc+20)+.ofNat offset ≠ stop) :
    HeaderCopyInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary large pc) (headerTiny large pc)
      isScalar isExternal native)) owned large fsBase d pc stop byte := by
  refine {
    hcodeDispatch := ?_
    hcodeQwords := ?_
    hcodeDwords := ?_
    hcodeTiny := ?_
    hc := ?_
    hQwordsOwned := resources.hQwordsOwned
    hDwordsOwned := resources.hDwordsOwned
    hTinyOwned := resources.hTinyOwned
    hSourceOwned := resources.hSourceOwned
    hseparate := resources.hseparate
    hsDispatch := hStopDispatch
    hsQwords := hStopQwords
    hsDwords := hStopDwords
    hsTiny := hStopTiny
    hlo := resources.hlo
    hhi := resources.hhi
    hread := resources.hread
    hstorage := resources.hstorage
  }
  · intro e offset hOffset
    exact headerCpu_scalar fsBase (headerOrdinary large pc) (headerTiny large pc) isScalar isExternal native
      ⟨e,pc+.ofNat offset⟩ (headerOrdinary_dispatch large pc offset hOffset)
  · intro e offset hOffset
    exact headerCpu_scalar fsBase (headerOrdinary large pc) (headerTiny large pc) isScalar isExternal native
      ⟨e,mapHeaderDispatchTarget large pc+.ofNat offset⟩ (headerOrdinary_qwords large pc offset hOffset)
  · intro e offset hOffset
    exact headerCpu_scalar fsBase (headerOrdinary large pc) (headerTiny large pc) isScalar isExternal native
      ⟨e,mapHeaderFourTarget large (pc+10)+.ofNat offset⟩ (headerOrdinary_dwords large pc offset hOffset)
  · intro e offset hOffset
    exact headerCpu_tiny fsBase (headerOrdinary large pc) (headerTiny large pc) isScalar isExternal native
      ⟨e,mapHeaderNonzeroTarget large (pc+20)+.ofNat offset⟩
      (headerOrdinary_tiny large pc offset hOffset) (headerTiny_inside large pc offset hOffset)
  · refine ⟨?_,?_,?_,?_⟩
    · have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias dispatchOffset
        29 d.dmem hSymbol hText hDispatchCount
      simpa only [hBase,Int64.toBitVec_ofNat',hDispatchCode] using h
    · have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias qwordsOffset
        57 d.dmem hSymbol hText hQwordsCount
      simpa only [hQwordsBase,Int64.toBitVec_ofNat',hQwordsCode] using h
    · have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias dwordsOffset
        24 d.dmem hSymbol hText hDwordsCount
      simpa only [hDwordsBase,Int64.toBitVec_ofNat',hDwordsCode] using h
    · have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias tinyOffset
        37 d.dmem hSymbol hText hTinyCount
      simpa only [hTinyBase,Int64.toBitVec_ofNat',hTinyCode] using h

end Mochi.Machine.Mmap

