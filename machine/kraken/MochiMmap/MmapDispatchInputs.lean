import MochiMmap.HeaderPrefixCpu
import MochiMmap.MmapHeaderInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- Both mmap outcomes retain their physical resources in the composed CPU. -/
def MmapWorldInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base headerBase : Int64)
    (dispatchOffset argsOffset : Nat) (owned : BitVec 64 → Prop)
    (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (inputs : MmapWorldInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc bytes fd)
    (hPC : pc=base+.ofNat argsOffset)
    (hHeader : headerBase=base+.ofNat dispatchOffset)
    (hBefore : argsOffset+36 ≤ dispatchOffset) (hBound : dispatchOffset+431 ≤ 2^64)
    (hPresent : native inputs.entry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase)
        (headerTiny false headerBase) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    MmapWorldInputs (headerCpu fsBase (headerOrdinary false headerBase)
      (headerTiny false headerBase) isScalar isExternal native) owned large fsBase d pc bytes fd := by
  refine inputs.retarget (shimCpu fsBase isScalar isExternal native)
    (headerCpu fsBase (headerOrdinary false headerBase)
      (headerTiny false headerBase) isScalar isExternal native)
    owned large fsBase d pc bytes fd ?_ ?_
  · intro e offset hOffset
    have h := headerCpu_prefix fsBase isScalar isExternal native base e dispatchOffset (argsOffset+offset)
      (by omega) hBound
    have hPoint : base+.ofNat (argsOffset+offset)=pc+.ofNat offset := by
      simp only [hPC,Int64.ofNat_add,Int64.add_assoc]
    simpa only [←hHeader,hPoint] using h
  · intro e
    exact nativePreserved ⟨e,inputs.entry⟩ hPresent


end Mochi.Machine.Mmap
