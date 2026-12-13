import MochiMmap.SuffixTarget
import MochiMmap.HeaderDispatchInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- The fetched external-object allocation joins the header CPU with the original IO postcondition. -/
def ExternalVexInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ExternalVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned fsBase d caller classPointer mapped size byte pc stop)
    (hPC : pc=headerCopyClose false base+19)
    (hAllocationPresent : native inputs.entry ≠ none)
    (hIOAllocationPresent : ∀ e represented, native (inputs.contexts e represented).entry ≠ none)
    (hIOHeartbeatPresent : ∀ e represented, native (inputs.contexts e represented).heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    ExternalVexInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned fsBase d caller classPointer mapped size byte pc stop := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned fsBase d caller classPointer mapped size byte pc stop ?_ ?_ ?_
  · intro e offset hOffset
    have h := headerCpu_close fsBase isScalar isExternal native base e (19+offset) (by omega)
    have hPoint : headerCopyClose false base+.ofNat (19+offset)=pc+.ofNat offset := by
      simp only [hPC,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 19 : Int64)=19 by rfl]
    simpa only [hPoint] using h
  · exact nativePreserved ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),inputs.entry⟩ hAllocationPresent
  · intro e represented
    let io := inputs.contexts e represented
    have hHeartbeatPC : pc+51=headerCopyClose false base+70 := by
      simp only [hPC,Int64.add_assoc,show (19+51 : Int64)=70 by decide]
    have hArgsPC : io.pc=headerCopyClose false base+75 := by
      rw [io.hPC,hHeartbeatPC]
      simp only [Int64.add_assoc,show (70+5 : Int64)=75 by decide]
    exact io.with_header_dispatch fsBase isScalar isExternal native base owned d e caller classPointer d.regs.r13
      mapped size byte stop (pc+51) hArgsPC hHeartbeatPC
      (hIOAllocationPresent e represented) (hIOHeartbeatPresent e represented) nativePreserved

end Mochi.Machine.Mmap

