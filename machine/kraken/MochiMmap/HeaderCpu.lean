import MochiMmap.ShimCpu
import MochiMmap.HeaderIOSuccess

namespace Mochi.Machine.Mmap

/-- Header windows use their existing scalar decoders, including word zero extension. -/
def headerCpu (fsBase : BitVec 64) (isHeader isTiny isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState) : Option Effects :=
  if isHeader s.pc then some (stepWith (fetchG fsBase) s)
  else if isTiny s.pc then some (stepWith (fetchH fsBase) s)
  else shimCpu fsBase isScalar isExternal native s

/-- The original fetched CPU is preserved outside the checked header windows. -/
theorem headerCpu_outside (fsBase : BitVec 64) (isHeader isTiny isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hHeader : isHeader s.pc=false) (hTiny : isTiny s.pc=false) :
    headerCpu fsBase isHeader isTiny isScalar isExternal native s=
      shimCpu fsBase isScalar isExternal native s := by
  simp only [headerCpu,hHeader,hTiny,Bool.false_eq_true,ite_false]

/-- Checked ordinary header windows retain the existing scalar instruction engine. -/
theorem headerCpu_scalar (fsBase : BitVec 64) (isHeader isTiny isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hHeader : isHeader s.pc=true) :
    optionalCpuEngine (headerCpu fsBase isHeader isTiny isScalar isExternal native) s=
      stepWith (fetchG fsBase) s := by
  simp only [optionalCpuEngine,headerCpu,hHeader,ite_true]

/-- The tiny-copy window uses the existing MOVZX word extension model. -/
theorem headerCpu_tiny (fsBase : BitVec 64) (isHeader isTiny isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hHeader : isHeader s.pc=false) (hTiny : isTiny s.pc=true) :
    optionalCpuEngine (headerCpu fsBase isHeader isTiny isScalar isExternal native) s=
      stepWith (fetchH fsBase) s := by
  simp only [optionalCpuEngine,headerCpu,hHeader,hTiny,Bool.false_eq_true,ite_false,ite_true]

/-- Finite loaded instruction windows have relocation-independent address selectors. -/
def instructionWindow (base pc : Int64) (length : Nat) : Bool :=
  (List.range length).any (fun offset => pc==base+.ofNat offset)

/-- Every byte of a checked instruction window selects that window. -/
theorem instructionWindow_inside (base : Int64) (length offset : Nat) (hOffset : offset < length) :
    instructionWindow base (base+.ofNat offset) length=true := by
  simp only [instructionWindow,List.any_eq_true]
  exact ⟨offset,List.mem_range.mpr hOffset,by simp⟩

/-- Disjoint addresses preserve the original dispatcher. -/
theorem instructionWindow_outside (base pc : Int64) (length : Nat)
    (hSeparate : ∀ offset, offset < length → pc ≠ base+.ofNat offset) :
    instructionWindow base pc length=false := by
  simp only [instructionWindow,List.any_eq_false]
  intro offset hOffset
  simpa only [beq_iff_eq] using hSeparate offset (List.mem_range.mp hOffset)

end Mochi.Machine.Mmap

