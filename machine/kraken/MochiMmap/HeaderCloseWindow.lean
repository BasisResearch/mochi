import MochiMmap.HeaderSelectors

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The successful close and IO suffix is disjoint from ordinary header windows. -/
theorem headerOrdinary_close (base : Int64) (offset : Nat) (hOffset : offset < 227) :
    headerOrdinary false base (headerCopyClose false base+.ofNat offset)=false := by
  simp only [headerOrdinary,headerCopyClose,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply instructionWindow_outside
    intro i hi
    have h := (code_offset_ne base i (39+offset) (by omega) (by omega)).symm
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base (39+offset) (279+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base (39+offset) (407+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using h

/-- The successful close and IO suffix is disjoint from the tiny header window. -/
theorem headerTiny_close (base : Int64) (offset : Nat) (hOffset : offset < 227) :
    headerTiny false base (headerCopyClose false base+.ofNat offset)=false := by
  simp only [headerTiny,headerCopyClose,Bool.false_eq_true,ite_false]
  apply instructionWindow_outside
  intro i hi
  have h := code_offset_ne base (39+offset) (336+i) (by omega) (by omega)
  simpa only [Int64.ofNat_add,Int64.add_assoc] using h

/-- Every fetched step in the existing successful suffix retains its old CPU semantics. -/
theorem headerCpu_close (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (d : MachineData) (offset : Nat) (hOffset : offset < 227) :
    optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native)
        ⟨d,headerCopyClose false base+.ofNat offset⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,headerCopyClose false base+.ofNat offset⟩ := by
  simp only [optionalCpuEngine,headerCpu,headerOrdinary_close base offset hOffset,
    headerTiny_close base offset hOffset,Bool.false_eq_true,ite_false]

end Mochi.Machine.Mmap

