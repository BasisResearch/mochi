import MochiMmap.HeaderScope

namespace Mochi.Machine.Mmap

/-- Constructor bytes outside the four header windows retain the old CPU effects. -/
theorem headerCpu_offset_unchanged (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64) (d : MachineData) (offset : Nat)
    (hBound : offset < 2^64) (hDispatch : 29 ≤ offset)
    (hBulk : offset < 279 ∨ 336 ≤ offset) (hTiny : offset < 336 ∨ 373 ≤ offset)
    (hDword : offset < 407 ∨ 431 ≤ offset) :
    optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native)
        ⟨d,base+.ofNat offset⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,base+.ofNat offset⟩ := by
  have distinct (other : Nat) (hOther : other < 2^64) (hDifferent : offset ≠ other) :
      base+.ofNat offset ≠ base+.ofNat other := by
    rcases Nat.lt_or_gt_of_ne hDifferent with before | after
    · exact code_offset_ne base offset other before hOther
    · exact (code_offset_ne base other offset after hBound).symm
  have ordinary : headerOrdinary false base (base+.ofNat offset)=false := by
    simp only [headerOrdinary,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply instructionWindow_outside
      intro i hi
      exact distinct i (by omega) (by omega)
    · apply instructionWindow_outside
      intro i hi
      have unequal := distinct (279+i) (by omega) (by omega)
      simpa only [Int64.ofNat_add,Int64.add_assoc] using unequal
    · apply instructionWindow_outside
      intro i hi
      have unequal := distinct (407+i) (by omega) (by omega)
      simpa only [Int64.ofNat_add,Int64.add_assoc] using unequal
  have tiny : headerTiny false base (base+.ofNat offset)=false := by
    simp only [headerTiny,Bool.false_eq_true,ite_false]
    apply instructionWindow_outside
    intro i hi
    have unequal := distinct (336+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc] using unequal
  simp only [optionalCpuEngine,headerCpu,ordinary,tiny,Bool.false_eq_true,ite_false]

end Mochi.Machine.Mmap

