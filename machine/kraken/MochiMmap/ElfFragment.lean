import MochiMmap.ElfText

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap.Elf

/-- A checked full-ELF symbol supplies every bounded internal instruction block. -/
theorem symbol_fragment_loaded (image : Input) (name : List UInt8) (symtab symbol load : Nat)
    (placement : Placement) (bias offset count : Nat) (mem : DataMem)
    (hSymbol : locateSymbol image name symtab symbol load=some placement)
    (hText : TextLoaded image placement.textOffset placement.textAddress placement.textSize bias mem)
    (hCount : offset+count ≤ placement.size) :
    BytesAt mem (BitVec.ofNat 64 (bias+placement.virtualAddress+offset))
      (image.slice (placement.fileOffset+offset) count) := by
  obtain ⟨_,_,hFile,_,hLower,hUpper,hOffset,_,_,_,_,_⟩ :=
    locateSymbol_bounds image name symtab symbol load placement hSymbol
  intro i hi
  have hIndex : i < count := by simpa [Input.slice,byteSlice] using hi
  have hTextIndex : placement.virtualAddress-placement.textAddress+offset+i < placement.textSize := by omega
  have hByte := hText (placement.virtualAddress-placement.textAddress+offset+i) hTextIndex
  have hRead : placement.textOffset+(placement.virtualAddress-placement.textAddress+offset+i) < image.size := by omega
  have hAddress : bias+placement.textAddress+(placement.virtualAddress-placement.textAddress+offset+i)=
      bias+placement.virtualAddress+offset+i := by omega
  rw [hAddress] at hByte
  simp only [Nat.add_assoc] at hRead
  simpa [Input.read,hRead,Input.slice,byteSlice,hIndex,BitVec.ofNat_add,BitVec.add_assoc,Nat.add_assoc,hOffset] using hByte

end Mochi.Machine.Mmap.Elf
