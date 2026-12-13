import MochiMmap.ConstructorCpu
import MochiMmap.World
import MochiMmap.ConstructorDispatch
import MochiMmap.ElfShimScope

namespace Mochi.Machine.Mmap

/-- The initializer uses its existing scalar decoder. Constructor code uses the
complete mixed decoder. Native and external actions retain their existing interfaces. -/
def shimCpu (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState) : Option Effects :=
  if isExternal s.pc then none else
    some (match native s.pc with
      | some execute => execute s
      | none => if isScalar s.pc then stepWith fetchF s
          else stepConstructorVectorUsing (fetchG fsBase) s)

/-- Scalar decoder selection supplies the old initializer equation for every memory value. -/
theorem shimCpu_scalar (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hScalar : isScalar s.pc=true) (hExternal : isExternal s.pc=false) (hNative : native s.pc=none) :
    optionalCpuEngine (shimCpu fsBase isScalar isExternal native) s=stepWith fetchF s := by
  simp only [optionalCpuEngine,shimCpu,hExternal,Bool.false_eq_true,ite_false,hNative,hScalar,ite_true]

/-- Mixed decoder selection preserves the complete constructor instruction effects. -/
theorem shimCpu_mixed (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hScalar : isScalar s.pc=false) (hExternal : isExternal s.pc=false) (hNative : native s.pc=none) :
    optionalCpuEngine (shimCpu fsBase isScalar isExternal native) s=
      stepConstructorVectorUsing (fetchG fsBase) s := by
  simp only [optionalCpuEngine,shimCpu,hExternal,Bool.false_eq_true,ite_false,hNative,hScalar]

/-- Native ABI effects are independent of the function's partial decoder selection. -/
theorem shimCpu_native (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (execute : MachineState → Effects)
    (hExternal : isExternal s.pc=false) (hNative : native s.pc=some execute) :
    optionalCpuEngine (shimCpu fsBase isScalar isExternal native) s=execute s := by
  simp only [optionalCpuEngine,shimCpu,hExternal,Bool.false_eq_true,ite_false,hNative]

/-- The selected open entry reaches the same external-world action. -/
theorem shimCpu_external (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hExternal : isExternal s.pc=true) :
    shimCpu fsBase isScalar isExternal native s=none := by
  simp only [shimCpu,hExternal,ite_true]

/-- The checked initializer range supplies all original C code equations. -/
theorem shimCpu_initializer (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (base : Int64)
    (hScope : ∀ offset, offset < 39 → Elf.ShimAddress image bias (base+.ofNat offset))
    (hScalar : ∀ offset, offset < 39 → isScalar (base+.ofNat offset)=true)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none) :
    ∀ d : MachineData, ∀ offset, offset < 39 →
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨d,base+.ofNat offset⟩=
        stepWith fetchF ⟨d,base+.ofNat offset⟩ := by
  intro d offset hOffset
  exact shimCpu_scalar fsBase isScalar isExternal native ⟨d,base+.ofNat offset⟩
    (hScalar offset hOffset) (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))

/-- Constructor addresses retain the prior fixed mixed CPU, including native dispatch. -/
theorem shimCpu_constructor (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hScalar : isScalar s.pc=false) :
    shimCpu fsBase isScalar isExternal native s=constructorCpu fsBase isExternal native s := by
  simp only [shimCpu,constructorCpu,hScalar,Bool.false_eq_true,ite_false]
  rfl


end Mochi.Machine.Mmap
