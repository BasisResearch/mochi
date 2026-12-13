import MochiMmap.IOHeaderResources
import MochiMmap.ExternalAllocInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- The previously fetched physical IO return is retained in the joined header CPU. -/
def IOFinishInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (before d caller : MachineData)
    (classPointer map mapped size : UInt64) (byte : BitVec 64 → UInt8) (stop heartbeatPC : Int64)
    (inputs : IOFinishInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned false fsBase before d caller classPointer map mapped size byte stop heartbeatPC)
    (hArgsPC : inputs.pc=headerCopyClose false base+75)
    (hHeartbeatPC : heartbeatPC=headerCopyClose false base+70)
    (hAllocationPresent : native inputs.entry ≠ none)
    (hHeartbeatPresent : native inputs.heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    IOFinishInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned false fsBase before d caller classPointer map mapped size byte stop heartbeatPC := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned false fsBase before d caller classPointer map mapped size byte stop heartbeatPC ?_ ?_ ?_ ?_ ?_
  · intro e offset hOffset
    have h := headerCpu_close fsBase isScalar isExternal native base e (75+offset) (by omega)
    have hPoint : headerCopyClose false base+.ofNat (75+offset)=inputs.pc+.ofNat offset := by
      simp only [hArgsPC,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 75 : Int64)=75 by rfl]
    simpa only [hPoint] using h
  · intro e offset hOffset
    have h := headerCpu_close fsBase isScalar isExternal native base e (190+offset) (by omega)
    have hPoint : headerCopyClose false base+.ofNat (190+offset)=
        ioSuccessEpiloguePC false (inputs.pc+19)+.ofNat offset := by
      have hConstant : (Int64.ofNat 190 : Int64)=75+19+Int64.ofNat 96 := by decide
      have h := congrArg (fun value : Int64 => headerCopyClose false base+value+.ofNat offset) hConstant
      simpa only [ioSuccessEpiloguePC,Bool.false_eq_true,ite_false,hArgsPC,Int64.ofNat_add,Int64.add_assoc] using h
    simpa only [hPoint] using h
  · intro e
    exact nativePreserved ⟨e,inputs.entry⟩ hAllocationPresent
  · have h := headerCpu_close fsBase isScalar isExternal native base d 70 (by decide)
    simpa only [hHeartbeatPC,show (Int64.ofNat 70 : Int64)=70 by rfl] using h
  · exact nativePreserved ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩ hHeartbeatPresent


end Mochi.Machine.Mmap

