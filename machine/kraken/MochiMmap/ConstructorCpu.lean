import MochiMmap.World
import MochiMmap.ConstructorDispatch
import MochiMmap.ElfShimScope
import MochiMmap.MmapCode

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- External actions and supplied native summaries override the complete fetched engine. -/
def constructorCpu (fsBase : BitVec 64) (isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState) : Option Effects :=
  if isExternal s.pc then none else
    some (match native s.pc with
      | some execute => execute s
      | none => stepConstructorVectorUsing (fetchG fsBase) s)

/-- Unshadowed C addresses execute the existing complete fetched instruction effects. -/
theorem constructorCpu_code (fsBase : BitVec 64) (isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hExternal : isExternal s.pc=false) (hNative : native s.pc=none) :
    optionalCpuEngine (constructorCpu fsBase isExternal native) s=
      stepConstructorVectorUsing (fetchG fsBase) s := by
  simp only [optionalCpuEngine,constructorCpu,hExternal,Bool.false_eq_true,ite_false,hNative]

/-- A selected native ABI summary uses the original effects interface. -/
theorem constructorCpu_native (fsBase : BitVec 64) (isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (execute : MachineState → Effects)
    (hExternal : isExternal s.pc=false) (hNative : native s.pc=some execute) :
    optionalCpuEngine (constructorCpu fsBase isExternal native) s=execute s := by
  simp only [optionalCpuEngine,constructorCpu,hExternal,Bool.false_eq_true,ite_false,hNative]

/-- The actual open entry reaches the existing external-world dispatcher. -/
theorem constructorCpu_external (fsBase : BitVec 64) (isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (s : MachineState)
    (hExternal : isExternal s.pc=true) :
    constructorCpu fsBase isExternal native s=none := by
  simp only [constructorCpu,hExternal,ite_true]

/-- Excluding native overrides from the checked ELF shim spans fixes every C step. -/
theorem constructorCpu_shim (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (s : MachineState) (hPC : Elf.ShimAddress image bias s.pc) :
    optionalCpuEngine (constructorCpu fsBase isExternal native) s=
      stepConstructorVectorUsing (fetchG fsBase) s := by
  exact constructorCpu_code fsBase isExternal native s (hExternal s.pc hPC) (hNative s.pc hPC)

/-- Loaded scalar instruction bytes determine the complete engine at a bounded offset. -/
theorem constructor_scalar_at (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (bytes : List UInt8) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec bytes) (hOffset : offset < bytes.length)
    (h4 : bytes[offset]! ≠ 0xc4) (h5 : bytes[offset]! ≠ 0xc5)
    (hf3 : bytes[offset]! ≠ 0xf3) (h66 : bytes[offset]! ≠ 0x66) (h0f : bytes[offset]! ≠ 0x0f) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  apply constructor_scalar_nonprefix lookup ⟨d,base+.ofNat offset⟩ bytes[offset]! _ h4 h5 hf3 h66 h0f
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes offset hOffset

/-- Every emitted mmap argument instruction uses the original fetched scalar semantics. -/
theorem mmap_args_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec mmapArgsBytes)
    (hOffset : offset ∈ [0,3,5,8,13,18]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact constructor_scalar_at lookup d base mmapArgsBytes _ hBytes
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The full mixed engine preserves the actual MAP_FAILED comparison and branch. -/
theorem mmap_result_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (mmapResultBytes large))
    (hOffset : offset ∈ [0,4]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large <;> (
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
    rcases hOffset with rfl | rfl
    · exact constructor_scalar_at lookup d base _ 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 4⟩ 0x84
      · simpa [mmapResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 4 (by decide)
      · have hByte := hBytes 5 (by decide)
        simpa [mmapResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
          show (BitVec.ofNat 64 4)+1#64=BitVec.ofNat 64 5 by decide] using hByte
      · decide)


end Mochi.Machine.Mmap
