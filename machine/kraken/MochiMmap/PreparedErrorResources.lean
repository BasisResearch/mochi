import MochiMmap.ErrorRouteResources

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The checked ELF supplies the saved errno and full path for the common decoder. -/
theorem prepared_error_args_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+6 ≤ placement.size)
    (hCode : image.slice (placement.fileOffset+argsOffset) 6=decodeErrorArgsBytes)
    (hMode : ∀ offset, offset < 6 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (cont : runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post fuel
      ⟨decodeErrorArgsData d,pc+6⟩) :
    runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post (fuel+2) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 6) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 6) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hBytes : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      6 d.dmem hSymbol hText hCount
    simpa only [hBase,Int64.toBitVec_ofNat',hCode] using h
  refine decode_error_args_loaded (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    fsBase d pc stop fuel post ?_ hBytes ?_ cont
  · intro e offset hOffset hCode
    have hSmall : offset < 6 := by simp at hOffset; omega
    rw [hEngine e offset hSmall]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      exact constructor_scalar_at (fetchG fsBase) e pc decodeErrorArgsBytes _ hCode
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro offset hOffset hEqual
    have hSmall : offset < 6 := by simp at hOffset; omega
    exact hStop (hEqual ▸ hScope offset hSmall)

end Mochi.Machine.Mmap

