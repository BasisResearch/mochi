import MochiMmap.ShimCpu
import MochiMmap.MapInitWorld
import MochiMmap.ConstructorCpu
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- All actual map stores, size load and branch retain their scalar effects. -/
theorem map_init_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (mapAllocInitBytes large))
    (hOffset : offset ∈ [0,5,12,16,19]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl | rfl | rfl <;>
    apply constructor_scalar_at lookup d base (mapAllocInitBytes large) _ hBytes <;>
    simp [mapAllocInitBytes]

/-- Readable stat size, writable map words and ownership for struct initialization. -/
structure MapInitRuntimeResources (owned : BitVec 64 → Prop)
    (large : Bool) (d : MachineData) (pc : Int64) (size : UInt64) where
  old0 : Int
  old8 : Int
  codeOwned : ∀ i, i < 21 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i
  sizeLoad : Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (if large then 64 else 48)) 8=some (size.toNat : Int)
  first : Mem.loadInt d.dmem d.regs.rax.toBitVec 8=some old0
  second : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8=some old8

/-- The complete ELF supplies every instruction in the two-word map initialization. -/
def MapInitRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias initOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (size : UInt64)
    (resources : MapInitRuntimeResources owned large d pc size)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+initOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : initOffset+21 ≤ placement.size)
    (hCode : image.slice (placement.fileOffset+initOffset) 21=mapAllocInitBytes large)
    (hMode : ∀ offset, offset < 21 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none) :
    MapInitInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc size := by
  have hLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias initOffset
    21 d.dmem hSymbol hText hCount
  refine {
    old0 := resources.old0
    old8 := resources.old8
    codeOwned := resources.codeOwned
    separate := resources.separate
    sizeLoad := resources.sizeLoad
    first := resources.first
    second := resources.second
    bytes := ?_
    code := ?_
  }
  · intro e offset hOffset hBytes
    have hBound : offset < 21 := by simp at hOffset; omega
    have hScope : Elf.ShimAddress image bias (pc+.ofNat offset) := by
      have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
        (initOffset+offset) (by omega)
      simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
    exact (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hBound)
      (hExternal _ hScope) (hNative _ hScope)).trans
      (map_init_constructor_engine (fetchG fsBase) large e pc offset hBytes hOffset)

  · simpa only [hBase,Int64.toBitVec_ofNat',hCode] using hLoaded

end Mochi.Machine.Mmap

