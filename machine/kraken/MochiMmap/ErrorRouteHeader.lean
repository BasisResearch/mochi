import MochiMmap.ErrorRouteResources
import MochiMmap.PreparedErrorResources
import MochiMmap.HeaderPrefixCpu

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

theorem open_error_route_header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias routeOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+routeOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : routeOffset+5 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+routeOffset) 3=errorPathBytes)
    (hJumpCode : image.slice (placement.fileOffset+(routeOffset+3)) 2=openErrorJumpBytes)
    (hMode : ∀ offset, offset < 5 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (headerBase : Int64)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 5 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (cont : runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel
      ⟨decodeErrorPathData d,(pc+3)-94⟩) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+2) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 5) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (routeOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 5) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hArgs : BytesAt d.dmem pc.toBitVec errorPathBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias routeOffset
      3 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hJump : BytesAt d.dmem (pc+3).toBitVec openErrorJumpBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (routeOffset+3)
      2 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 3=BitVec.ofNat 64 3 by rfl,hJumpCode] using h
  refine open_error_route_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
    fsBase d pc stop fuel post ?_ ?_ hArgs hJump ?_ ?_ cont
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) d pc errorPathBytes 0 hArgs
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (decodeErrorPathData d) 3 (by decide)
    rw [show (Int64.ofNat 3 : Int64)=3 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,decodeErrorPathData] using
      constructor_scalar_at (fetchG fsBase) (decodeErrorPathData d) (pc+3) openErrorJumpBytes 0 hJump
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 3 (by decide)
    rw [show (Int64.ofNat 3 : Int64)=3 by rfl] at h
    exact hStop (hEqual ▸ h)

theorem mmap_error_route_header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias routeOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+routeOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : routeOffset+11 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+routeOffset) 6=decodeErrorArgsBytes)
    (hJumpCode : image.slice (placement.fileOffset+(routeOffset+6)) 5=mmapErrorJumpBytes)
    (hMode : ∀ offset, offset < 11 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (headerBase : Int64)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 11 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (cont : runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel
      ⟨decodeErrorArgsData d,(pc+6)-222⟩) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 11) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (routeOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 11) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias routeOffset
      6 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hJump : BytesAt d.dmem (pc+6).toBitVec mmapErrorJumpBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (routeOffset+6)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 6=BitVec.ofNat 64 6 by rfl,hJumpCode] using h
  refine mmap_error_route_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
    fsBase d pc stop fuel post ?_ ?_ hArgs hJump ?_ ?_ cont
  · intro e offset hOffset hBytes
    have hSmall : offset < 11 := by simp at hOffset; omega
    rw [hEngine e offset hSmall]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      exact constructor_scalar_at (fetchG fsBase) e pc decodeErrorArgsBytes _ hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (decodeErrorArgsData d) 6 (by decide)
    rw [show (Int64.ofNat 6 : Int64)=6 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,decodeErrorArgsData] using
      constructor_scalar_at (fetchG fsBase) (decodeErrorArgsData d) (pc+6) mmapErrorJumpBytes 0 hJump
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro offset hOffset hEqual
    have hSmall : offset < 11 := by simp at hOffset; omega
    exact hStop (hEqual ▸ hScope offset hSmall)
  · intro hEqual
    have h := hScope 6 (by decide)
    rw [show (Int64.ofNat 6 : Int64)=6 by rfl] at h
    exact hStop (hEqual ▸ h)

theorem no_memory_error_route_header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias routeOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+routeOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : routeOffset+13 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+routeOffset) 8=noMemoryArgsBytes)
    (hJumpCode : image.slice (placement.fileOffset+(routeOffset+8)) 5=noMemoryErrorJumpBytes)
    (hMode : ∀ offset, offset < 13 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (headerBase : Int64)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 13 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (cont : runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel
      ⟨noMemoryArgsData d,(pc+8)-276⟩) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 13) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (routeOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 13) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hArgs : BytesAt d.dmem pc.toBitVec noMemoryArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias routeOffset
      8 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hJump : BytesAt d.dmem (pc+8).toBitVec noMemoryErrorJumpBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (routeOffset+8)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 8=BitVec.ofNat 64 8 by rfl,hJumpCode] using h
  refine no_memory_error_route_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
    fsBase d pc stop fuel post ?_ ?_ hArgs hJump ?_ ?_ cont
  · intro e offset hOffset hBytes
    have hSmall : offset < 13 := by simp at hOffset; omega
    rw [hEngine e offset hSmall]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      exact constructor_scalar_at (fetchG fsBase) e pc noMemoryArgsBytes _ hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (noMemoryArgsData d) 8 (by decide)
    rw [show (Int64.ofNat 8 : Int64)=8 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,noMemoryArgsData] using
      constructor_scalar_at (fetchG fsBase) (noMemoryArgsData d) (pc+8) noMemoryErrorJumpBytes 0 hJump
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro offset hOffset hEqual
    have hSmall : offset < 13 := by simp at hOffset; omega
    exact hStop (hEqual ▸ hScope offset hSmall)
  · intro hEqual
    have h := hScope 8 (by decide)
    rw [show (Int64.ofNat 8 : Int64)=8 by rfl] at h
    exact hStop (hEqual ▸ h)

theorem prepared_error_args_header_from_elf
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
    (headerBase : Int64)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 6 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (cont : runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel
      ⟨decodeErrorArgsData d,pc+6⟩) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+2) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 6) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 6) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hBytes : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      6 d.dmem hSymbol hText hCount
    simpa only [hBase,Int64.toBitVec_ofNat',hCode] using h
  refine decode_error_args_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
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

