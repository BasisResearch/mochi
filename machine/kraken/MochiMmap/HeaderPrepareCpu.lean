import MochiMmap.HeaderSelectors

namespace Mochi.Machine.Mmap

/-- The pointer/count preparation precedes every ordinary header window. -/
theorem headerOrdinary_before (base : Int64) (offset : Nat) (hOffset : offset < 16) :
    headerOrdinary false (base+16) (base+.ofNat offset)=false := by
  simp only [headerOrdinary,Bool.false_eq_true,ite_false,Bool.or_eq_false_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset (16+i) (by omega) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 16 : Int64)=16 by rfl] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset (295+i) (by omega) (by omega)
    have hc : (Int64.ofNat 295 : Int64)=16+Int64.ofNat 279 := by decide
    simpa only [Int64.ofNat_add,hc,Int64.add_assoc] using h
  · apply instructionWindow_outside
    intro i hi
    have h := code_offset_ne base offset (423+i) (by omega) (by omega)
    have hc : (Int64.ofNat 423 : Int64)=16+Int64.ofNat 407 := by decide
    simpa only [Int64.ofNat_add,hc,Int64.add_assoc] using h

/-- The pointer/count preparation precedes the tiny header window. -/
theorem headerTiny_before (base : Int64) (offset : Nat) (hOffset : offset < 16) :
    headerTiny false (base+16) (base+.ofNat offset)=false := by
  simp only [headerTiny,Bool.false_eq_true,ite_false]
  apply instructionWindow_outside
  intro i hi
  have h := code_offset_ne base offset (352+i) (by omega) (by omega)
  have hc : (Int64.ofNat 352 : Int64)=16+Int64.ofNat 336 := by decide
  simpa only [Int64.ofNat_add,hc,Int64.add_assoc] using h

/-- The prior fetched constructor engine is retained on every preparation byte. -/
theorem headerCpu_before (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (d : MachineData) (offset : Nat) (hOffset : offset < 16) :
    optionalCpuEngine (headerCpu fsBase (headerOrdinary false (base+16)) (headerTiny false (base+16)) isScalar isExternal native)
        ⟨d,base+.ofNat offset⟩=
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,base+.ofNat offset⟩ := by
  simp only [optionalCpuEngine,headerCpu,headerOrdinary_before base offset hOffset,
    headerTiny_before base offset hOffset,Bool.false_eq_true,ite_false]

end Mochi.Machine.Mmap

