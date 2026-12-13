import MochiMmap.SuffixTarget
import MochiMmap.ExternalHeaderInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- The first heartbeat and its realized external/IO suffix retain the joined CPU. -/
def HeartbeatVexInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : HeartbeatVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned fsBase d caller classPointer mapped size byte pc stop)
    (hPC : pc=headerCopyClose false base+14)
    (hHeartbeatPresent : native inputs.entry ≠ none)
    (hExternalPresent : ∀ e frame live, native (inputs.contexts e frame live).entry ≠ none)
    (hIOAllocationPresent : ∀ e frame live after represented,
      native ((inputs.contexts e frame live).contexts after represented).entry ≠ none)
    (hIOHeartbeatPresent : ∀ e frame live after represented,
      native ((inputs.contexts e frame live).contexts after represented).heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    HeartbeatVexInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned fsBase d caller classPointer mapped size byte pc stop := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned fsBase d caller classPointer mapped size byte pc stop ?_ ?_ ?_
  · have h := headerCpu_close fsBase isScalar isExternal native base d 14 (by decide)
    simpa only [hPC,show (Int64.ofNat 14 : Int64)=14 by rfl] using h
  · exact nativePreserved ⟨nearCallData d (pc+5),inputs.entry⟩ hHeartbeatPresent
  · intro e frame live
    have hNext : pc+5=headerCopyClose false base+19 := by
      simp only [hPC,Int64.add_assoc,show (14+5 : Int64)=19 by decide]
    exact (inputs.contexts e frame live).with_header_dispatch fsBase isScalar isExternal native base owned e caller
      classPointer mapped size byte (pc+5) stop hNext (hExternalPresent e frame live)
      (hIOAllocationPresent e frame live) (hIOHeartbeatPresent e frame live) nativePreserved

/-- The registered class word feeds the same realized heartbeat suffix in the joined CPU. -/
def ClassVexInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ClassVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned fsBase d caller classPointer mapped size byte pc stop)
    (hPC : pc=headerCopyClose false base+7)
    (hHeartbeatPresent : native inputs.heartbeat.entry ≠ none)
    (hExternalPresent : ∀ e frame live, native (inputs.heartbeat.contexts e frame live).entry ≠ none)
    (hIOAllocationPresent : ∀ e frame live after represented,
      native ((inputs.heartbeat.contexts e frame live).contexts after represented).entry ≠ none)
    (hIOHeartbeatPresent : ∀ e frame live after represented,
      native ((inputs.heartbeat.contexts e frame live).contexts after represented).heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    ClassVexInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned fsBase d caller classPointer mapped size byte pc stop := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned fsBase d caller classPointer mapped size byte pc stop ?_ ?_
  · have h := headerCpu_close fsBase isScalar isExternal native base d 7 (by decide)
    simpa only [hPC,show (Int64.ofNat 7 : Int64)=7 by rfl] using h
  · have hNext : pc+7=headerCopyClose false base+14 := by
      simp only [hPC,Int64.add_assoc,show (7+7 : Int64)=14 by decide]
    exact inputs.heartbeat.with_header_dispatch fsBase isScalar isExternal native base owned
      {d with regs := {d.regs with rbp := classPointer}} caller classPointer mapped size byte (pc+7) stop
      hNext hHeartbeatPresent hExternalPresent hIOAllocationPresent hIOHeartbeatPresent nativePreserved

/-- The original physical close and represented IO return execute in the joined header CPU. -/
def CloseVexInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : CloseVexInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned fsBase d caller classPointer mapped size byte pc stop)
    (hPC : pc=headerCopyClose false base)
    (hClosePresent : native inputs.entry ≠ none)
    (hHeartbeatPresent : ∀ afterClose closeFrame closeLive,
      native (inputs.contexts afterClose closeFrame closeLive).heartbeat.entry ≠ none)
    (hExternalPresent : ∀ afterClose closeFrame closeLive, ∀ e frame live,
      native ((inputs.contexts afterClose closeFrame closeLive).heartbeat.contexts e frame live).entry ≠ none)
    (hIOAllocationPresent : ∀ afterClose closeFrame closeLive, ∀ e frame live after represented,
      native (((inputs.contexts afterClose closeFrame closeLive).heartbeat.contexts e frame live).contexts after represented).entry ≠ none)
    (hIOHeartbeatPresent : ∀ afterClose closeFrame closeLive, ∀ e frame live after represented,
      native (((inputs.contexts afterClose closeFrame closeLive).heartbeat.contexts e frame live).contexts after represented).heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    CloseVexInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned fsBase d caller classPointer mapped size byte pc stop := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned fsBase d caller classPointer mapped size byte pc stop ?_ ?_ ?_ ?_
  · have h := headerCpu_close fsBase isScalar isExternal native base d 0 (by decide)
    simpa only [hPC,show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using h
  · have h := headerCpu_close fsBase isScalar isExternal native base (closeArgsData d) 2 (by decide)
    simpa only [hPC,show (Int64.ofNat 2 : Int64)=2 by rfl] using h
  · exact nativePreserved ⟨nearCallData (closeArgsData d) ((pc+2)+5),inputs.entry⟩ hClosePresent
  · intro afterClose closeFrame closeLive
    have hNext : pc+7=headerCopyClose false base+7 := by rw [hPC]
    exact (inputs.contexts afterClose closeFrame closeLive).with_header_dispatch fsBase isScalar isExternal native base
      owned afterClose caller classPointer mapped size byte (pc+7) stop hNext
      (hHeartbeatPresent afterClose closeFrame closeLive) (hExternalPresent afterClose closeFrame closeLive)
      (hIOAllocationPresent afterClose closeFrame closeLive) (hIOHeartbeatPresent afterClose closeFrame closeLive) nativePreserved

end Mochi.Machine.Mmap

