import MochiMmap.ElfText

namespace Mochi.Machine.Mmap.Elf

/-- Every function emitted from the pinned mmap shim, including its private callbacks. -/
def shimNames : List (List UInt8) :=
  (["map_foreach", "map_init", "map_finalize", "slice", "mochi_mmap_open",
    "mochi_mmap_size", "mochi_mmap_u8", "mochi_mmap_u64", "mochi_mmap_slice",
    "mochi_mmap_eq", "mochi_mmap_model"] : List String).map (fun name => name.toUTF8.data.toList)

/-- A checked ELF function contributes every byte of its relocated sized symbol. -/
def ShimAddress (image : Input) (bias : Nat) (pc : Int64) : Prop :=
  ∃ name, name ∈ shimNames ∧ ∃ symtab symbol load placement,
    locateSymbol image name symtab symbol load=some placement ∧
    ∃ offset, offset < placement.size ∧ pc=Int64.ofNat (bias+placement.virtualAddress+offset)

/-- Checked placement makes the complete C symbol range part of the shim predicate. -/
theorem shim_symbol_span (image : Input) (bias : Nat) (name : List UInt8)
    (symtab symbol load : Nat) (placement : Placement)
    (hName : name ∈ shimNames)
    (hSymbol : locateSymbol image name symtab symbol load=some placement)
    (offset : Nat) (hOffset : offset < placement.size) :
    ShimAddress image bias (Int64.ofNat (bias+placement.virtualAddress+offset)) := by
  exact ⟨name,hName,symtab,symbol,load,placement,hSymbol,offset,hOffset,rfl⟩

/-- A nonempty checked C function has its actual entry inside the shim predicate. -/
theorem shim_symbol_entry (image : Input) (bias : Nat) (name : List UInt8)
    (symtab symbol load : Nat) (placement : Placement)
    (hName : name ∈ shimNames)
    (hSymbol : locateSymbol image name symtab symbol load=some placement) :
    ShimAddress image bias (Int64.ofNat (bias+placement.virtualAddress)) := by
  have positive := (locateSymbol_bounds image name symtab symbol load placement hSymbol).2.1
  simpa only [Nat.add_zero] using shim_symbol_span image bias name symtab symbol load placement hName hSymbol 0 positive

/-- A native-only step excludes every byte of each checked C function. -/
theorem native_excludes_shim_symbol (image : Input) (bias : Nat) (pc : Int64)
    (hNative : ¬ShimAddress image bias pc) (name : List UInt8)
    (symtab symbol load : Nat) (placement : Placement)
    (hName : name ∈ shimNames)
    (hSymbol : locateSymbol image name symtab symbol load=some placement) :
    ∀ offset, offset < placement.size → pc ≠ Int64.ofNat (bias+placement.virtualAddress+offset) := by
  intro offset hOffset hPC
  apply hNative
  rw [hPC]
  exact shim_symbol_span image bias name symtab symbol load placement hName hSymbol offset hOffset

end Mochi.Machine.Mmap.Elf
