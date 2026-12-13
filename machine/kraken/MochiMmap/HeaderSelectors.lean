import MochiMmap.HeaderCpu

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The emitted dispatch and ordinary copy windows retain the scalar decoder. -/
def headerOrdinary (large : Bool) (base address : Int64) : Bool :=
  instructionWindow base address 29 ||
    instructionWindow (base+.ofNat (if large then 285 else 279)) address 57 ||
    instructionWindow (base+.ofNat (if large then 413 else 407)) address 24

/-- The emitted tiny-copy window includes its word zero-extension instruction. -/
def headerTiny (large : Bool) (base address : Int64) : Bool :=
  instructionWindow (base+.ofNat (if large then 342 else 336)) address 37

/-- Every dispatch byte selects the existing ordinary scalar decoder. -/
theorem headerOrdinary_dispatch (large : Bool) (base : Int64) (offset : Nat) (hOffset : offset < 29) :
    headerOrdinary large base (base+.ofNat offset)=true := by
  simp only [headerOrdinary,instructionWindow_inside base 29 offset hOffset,Bool.true_or]

/-- Every bulk-copy byte selects the existing ordinary scalar decoder. -/
theorem headerOrdinary_qwords (large : Bool) (base : Int64) (offset : Nat) (hOffset : offset < 57) :
    headerOrdinary large base (mapHeaderDispatchTarget large base+.ofNat offset)=true := by
  simp only [headerOrdinary,mapHeaderDispatchTarget,
    instructionWindow_inside _ 57 offset hOffset,Bool.or_true,Bool.true_or]

/-- Every dword-copy byte selects the existing ordinary scalar decoder. -/
theorem headerOrdinary_dwords (large : Bool) (base : Int64) (offset : Nat) (hOffset : offset < 24) :
    headerOrdinary large base (mapHeaderFourTarget large (base+10)+.ofNat offset)=true := by
  have hBase : mapHeaderFourTarget large (base+10)=base+.ofNat (if large then 413 else 407) := by
    cases large <;> simp only [mapHeaderFourTarget,Bool.false_eq_true,ite_false,ite_true,Int64.add_assoc,
      show (10+Int64.ofNat 403 : Int64)=Int64.ofNat 413 by decide,
      show (10+Int64.ofNat 397 : Int64)=Int64.ofNat 407 by decide]
  simp only [headerOrdinary,hBase,instructionWindow_inside _ 24 offset hOffset,Bool.or_true]

/-- Every tiny-copy byte selects the existing word-extension scalar decoder. -/
theorem headerTiny_inside (large : Bool) (base : Int64) (offset : Nat) (hOffset : offset < 37) :
    headerTiny large base (mapHeaderNonzeroTarget large (base+20)+.ofNat offset)=true := by
  have hBase : mapHeaderNonzeroTarget large (base+20)=base+.ofNat (if large then 342 else 336) := by
    cases large <;> simp only [mapHeaderNonzeroTarget,Bool.false_eq_true,ite_false,ite_true,Int64.add_assoc,
      show (20+Int64.ofNat 322 : Int64)=Int64.ofNat 342 by decide,
      show (20+Int64.ofNat 316 : Int64)=Int64.ofNat 336 by decide]
  simp only [headerTiny,hBase,instructionWindow_inside _ 37 offset hOffset]

/-- The tiny-copy bytes are disjoint from every ordinary header window. -/
theorem headerOrdinary_tiny (large : Bool) (base : Int64) (offset : Nat) (hOffset : offset < 37) :
    headerOrdinary large base (mapHeaderNonzeroTarget large (base+20)+.ofNat offset)=false := by
  cases large
  · simp only [headerOrdinary,mapHeaderNonzeroTarget,Bool.false_eq_true,ite_false,
      Int64.add_assoc,show (20+Int64.ofNat 316 : Int64)=Int64.ofNat 336 by decide,
      Bool.or_eq_false_iff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply instructionWindow_outside
      intro i hi
      have h := (code_offset_ne base (0+i) (336+offset) (by omega) (by omega)).symm
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,Int64.zero_add] using h
    · apply instructionWindow_outside
      intro i hi
      have h := (code_offset_ne base (279+i) (336+offset) (by omega) (by omega)).symm
      simpa only [Int64.ofNat_add,Int64.add_assoc,] using h
    · apply instructionWindow_outside
      intro i hi
      have h := code_offset_ne base (336+offset) (407+i) (by omega) (by omega)
      simpa only [Int64.ofNat_add,Int64.add_assoc,] using h
  · simp only [headerOrdinary,mapHeaderNonzeroTarget,ite_true,
      Int64.add_assoc,show (20+Int64.ofNat 322 : Int64)=Int64.ofNat 342 by decide,
      Bool.or_eq_false_iff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply instructionWindow_outside
      intro i hi
      have h := (code_offset_ne base (0+i) (342+offset) (by omega) (by omega)).symm
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero,Int64.zero_add] using h
    · apply instructionWindow_outside
      intro i hi
      have h := (code_offset_ne base (285+i) (342+offset) (by omega) (by omega)).symm
      simpa only [Int64.ofNat_add,Int64.add_assoc,] using h
    · apply instructionWindow_outside
      intro i hi
      have h := code_offset_ne base (342+offset) (413+i) (by omega) (by omega)
      simpa only [Int64.ofNat_add,Int64.add_assoc,] using h
end Mochi.Machine.Mmap

