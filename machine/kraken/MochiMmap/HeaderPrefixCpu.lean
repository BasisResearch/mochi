import MochiMmap.HeaderScope

namespace Mochi.Machine.Mmap

/-- The constructor prefix is disjoint from every ordinary header window. -/
theorem headerOrdinary_prefix (base : Int64) (dispatchOffset offset : Nat)
    (hOffset : offset < dispatchOffset) (hBound : dispatchOffset+431 ≤ 2^64) :
    headerOrdinary false (base+.ofNat dispatchOffset) (base+.ofNat offset)=false := by
  simp only [headerOrdinary,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset (dispatchOffset+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset ((dispatchOffset+279)+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset ((dispatchOffset+407)+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h

/-- The constructor prefix is disjoint from the word-extension header window. -/
theorem headerTiny_prefix (base : Int64) (dispatchOffset offset : Nat)
    (hOffset : offset < dispatchOffset) (hBound : dispatchOffset+431 ≤ 2^64) :
    headerTiny false (base+.ofNat dispatchOffset) (base+.ofNat offset)=false := by
  simp only [headerTiny,Bool.false_eq_true,ite_false]
  apply instructionWindow_outside
  intro i hi
  have h := code_offset_ne base offset ((dispatchOffset+336)+i) (by omega) (by omega)
  simpa only [Int64.ofNat_add,Int64.add_assoc] using h

/-- Every constructor-prefix C step retains the previously fetched CPU effects. -/
theorem headerCpu_prefix (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (d : MachineData) (dispatchOffset offset : Nat)
    (hOffset : offset < dispatchOffset) (hBound : dispatchOffset+431 ≤ 2^64) :
    optionalCpuEngine (headerCpu fsBase (headerOrdinary false (base+.ofNat dispatchOffset))
      (headerTiny false (base+.ofNat dispatchOffset)) isScalar isExternal native) ⟨d,base+.ofNat offset⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,base+.ofNat offset⟩ := by
  simp only [optionalCpuEngine,headerCpu,headerOrdinary_prefix base dispatchOffset offset hOffset hBound,
    headerTiny_prefix base dispatchOffset offset hOffset hBound,Bool.false_eq_true,ite_false]

/-- The selected external-world action retains the original optional-CPU result. -/
theorem headerCpu_external_preserved
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias dispatchOffset : Nat) (base : Int64) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hCount : dispatchOffset+431 ≤ placement.size)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (state : MachineState) (hSelected : isExternal state.pc=true) :
    headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native state=
      shimCpu fsBase isScalar isExternal native state := by
  have hHeader : headerOrdinary false base state.pc=false := by
    cases h : headerOrdinary false base state.pc with
    | false => rfl
    | true =>
      have hFalse := hExternal state.pc
        (headerOrdinary_shim image name symtab symbol load placement bias dispatchOffset base state.pc
          hName hSymbol hBase hCount h)
      rw [hSelected] at hFalse
      contradiction
  have hTiny : headerTiny false base state.pc=false := by
    cases h : headerTiny false base state.pc with
    | false => rfl
    | true =>
      have hFalse := hExternal state.pc
        (headerTiny_shim image name symtab symbol load placement bias dispatchOffset base state.pc
          hName hSymbol hBase hCount h)
      rw [hSelected] at hFalse
      contradiction
  exact headerCpu_outside fsBase (headerOrdinary false base) (headerTiny false base)
    isScalar isExternal native state hHeader hTiny

end Mochi.Machine.Mmap

