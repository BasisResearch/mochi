import MochiMmap.HeaderSelectors
import MochiMmap.ElfShimScope

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- A selected byte has a bounded offset in its instruction window. -/
theorem instructionWindow_member (base point : Int64) (length : Nat)
    (hSelected : instructionWindow base point length=true) :
    ∃ offset, offset < length ∧ point=base+.ofNat offset := by
  simp only [instructionWindow,List.any_eq_true] at hSelected
  obtain ⟨offset,hOffset,hPoint⟩ := hSelected
  exact ⟨offset,List.mem_range.mp hOffset,by simpa only [beq_iff_eq] using hPoint⟩

attribute [local irreducible] instructionWindow headerOrdinary headerTiny

/-- An ELF-contained instruction window lies entirely in the checked shim scope. -/
theorem instructionWindow_shim
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias start length : Nat) (base point : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+start))
    (hCount : start+length ≤ placement.size)
    (hSelected : instructionWindow base point length=true) :
    Elf.ShimAddress image bias point := by
  obtain ⟨offset,hOffset,hPoint⟩ := instructionWindow_member base point length hSelected
  have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
    (start+offset) (by omega)
  simpa only [hPoint,hBase,Int64.ofNat_add,Int64.add_assoc] using h

/-- Ordinary header selection stays inside the ELF's constructor symbol. -/
theorem headerOrdinary_shim
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset : Nat) (base point : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hCount : dispatchOffset+431 ≤ placement.size)
    (hSelected : headerOrdinary false base point=true) :
    Elf.ShimAddress image bias point := by
  simp only [headerOrdinary,Bool.false_eq_true,ite_false,Bool.or_eq_true] at hSelected
  rcases hSelected with (hDispatch | hQwords) | hDwords
  · exact instructionWindow_shim image name symtab symbol load placement bias dispatchOffset 29 base point
      hName hSymbol hBase (by omega) hDispatch
  · apply instructionWindow_shim image name symtab symbol load placement bias (dispatchOffset+279) 57
      (base+.ofNat 279) point hName hSymbol _ (by omega) hQwords
    simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
  · apply instructionWindow_shim image name symtab symbol load placement bias (dispatchOffset+407) 24
      (base+.ofNat 407) point hName hSymbol _ (by omega) hDwords
    simp only [hBase,Int64.ofNat_add,Int64.add_assoc]

/-- Tiny-copy selection stays inside the ELF's constructor symbol. -/
theorem headerTiny_shim
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset : Nat) (base point : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hCount : dispatchOffset+431 ≤ placement.size)
    (hSelected : headerTiny false base point=true) :
    Elf.ShimAddress image bias point := by
  simp only [headerTiny,Bool.false_eq_true,ite_false] at hSelected
  apply instructionWindow_shim image name symtab symbol load placement bias (dispatchOffset+336) 37
    (base+.ofNat 336) point hName hSymbol _ (by omega) hSelected
  simp only [hBase,Int64.ofNat_add,Int64.add_assoc]

/-- Every selected native action retains its old CPU effects in the composed model. -/
theorem headerCpu_native_preserved
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset : Nat) (base : Int64) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hCount : dispatchOffset+431 ≤ placement.size)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (state : MachineState) (hPresent : native state.pc ≠ none) :
    optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state := by
  have hHeader : headerOrdinary false base state.pc=false := by
    cases h : headerOrdinary false base state.pc with
    | false => rfl
    | true =>
      exact False.elim (hPresent (hNative state.pc
        (headerOrdinary_shim image name symtab symbol load placement bias dispatchOffset base state.pc
          hName hSymbol hBase hCount h)))
  have hTiny : headerTiny false base state.pc=false := by
    cases h : headerTiny false base state.pc with
    | false => rfl
    | true =>
      exact False.elim (hPresent (hNative state.pc
        (headerTiny_shim image name symtab symbol load placement bias dispatchOffset base state.pc
          hName hSymbol hBase hCount h)))
  simp only [optionalCpuEngine,headerCpu,hHeader,hTiny,Bool.false_eq_true,ite_false]

end Mochi.Machine.Mmap

