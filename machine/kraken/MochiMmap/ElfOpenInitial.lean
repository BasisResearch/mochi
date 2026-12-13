import MochiMmap.ShimCpu
import MochiMmap.OpenEngine
import MochiMmap.ElfFragment
import MochiMmap.CodeBoundary

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The complete ELF and fixed fetched CPU supply the first post-once preparation. -/
theorem OpenInitialInputs.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias initialOffset : Nat) (large : Bool) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+initialOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : initialOffset+(if large then 52 else 51) ≤ placement.size)
    (hInitialCode : image.slice (placement.fileOffset+initialOffset) (if large then 2 else 6)=openInitialBytes large)
    (hTagCode : image.slice (placement.fileOffset+(initialOffset+(if large then 46 else 45))) 6=openTagBytes large)
    (hMode : ∀ offset, offset < (if large then 52 else 51) → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStringTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1=some 249) :
    OpenInitialInputs (shimCpu fsBase isScalar isExternal native) large fsBase d pc := by
  have hRawInitial := Elf.symbol_fragment_loaded image name symtab symbol load placement bias initialOffset
    (if large then 2 else 6) d.dmem hSymbol hText (by cases large <;> simp at hCount ⊢ <;> omega)
  have hRawTag := Elf.symbol_fragment_loaded image name symtab symbol load placement bias
    (initialOffset+(if large then 46 else 45)) 6 d.dmem hSymbol hText
    (by cases large <;> simp at hCount ⊢ <;> omega)
  have hScope (offset : Nat) (hOffset : offset < (if large then 52 else 51)) :
      Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (initialOffset+offset) (by omega)
    simpa only [hBase, Int64.ofNat_add, Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < (if large then 52 else 51)) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  refine {
    initialCode := ?_
    tagCode := ?_
    initialBytes := ?_
    tagBytes := ?_
    initialDistinct := ?_
    tagDistinct := ?_
    stringTag := hStringTag
  }
  · intro e offset hOffset hBytes
    have hBound : offset < (if large then 52 else 51) := by
      cases large <;> simp at hOffset ⊢ <;> omega
    exact (hEngine e offset hBound).trans
      (open_initial_constructor_engine (fetchG fsBase) large e pc offset hBytes hOffset)
  · intro e offset hOffset hBytes
    have hBound : (if large then 46 else 45)+offset < (if large then 52 else 51) := by
      cases large <;> simp at hOffset ⊢ <;> omega
    have hPoint : optionalCpuEngine (shimCpu fsBase isScalar isExternal native)
        ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat offset⟩ := by
      simpa only [Int64.ofNat_add, Int64.add_assoc] using
        hEngine e ((if large then 46 else 45)+offset) hBound
    apply hPoint.trans
    cases large with
    | false => exact open_tag_constructor_engine (fetchG fsBase) false e (pc+45) offset hBytes hOffset
    | true => exact open_tag_constructor_engine (fetchG fsBase) true e (pc+46) offset hBytes hOffset
  · simpa only [hBase, Int64.toBitVec_ofNat', hInitialCode] using hRawInitial
  · simpa only [hBase, Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.ofNat_add, BitVec.add_assoc,
      hTagCode] using hRawTag
  · intro offset hOffset
    have hSmall : offset < 8 := by cases large <;> simp at hOffset <;> omega
    simpa only [show (Int64.ofNat 8 : Int64)=8 by rfl] using code_offset_ne pc offset 8 hSmall (by decide)
  · intro offset hOffset
    have hLarge : 8 < (if large then 46 else 45)+offset := by cases large <;> simp at hOffset ⊢ <;> omega
    have hBound : (if large then 46 else 45)+offset < 2^64 := by cases large <;> simp at hOffset ⊢ <;> omega
    have hSeparate := (code_offset_ne pc 8 _ hLarge hBound).symm
    simpa only [Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 8 : Int64)=8 by rfl] using hSeparate

end Mochi.Machine.Mmap