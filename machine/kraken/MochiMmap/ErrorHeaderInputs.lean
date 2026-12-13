import MochiMmap.ErrorIOInputs
import MochiMmap.HeaderCloseWindow

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The original error IO return transfers across its actual C and native sites. -/
def ErrorHeartbeatInputs.retarget
    (executeBefore executeAfter : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC : Int64)
    (inputs : ErrorHeartbeatInputs executeBefore owned large fsBase d caller stop heartbeatPC)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 73 →
      executeAfter ⟨e,inputs.pc+.ofNat offset⟩=executeBefore ⟨e,inputs.pc+.ofNat offset⟩)
    (hAllocation : ∀ e : MachineData, executeAfter ⟨e,inputs.entry⟩=executeBefore ⟨e,inputs.entry⟩)
    (hHeartbeat : executeAfter ⟨d,heartbeatPC⟩=executeBefore ⟨d,heartbeatPC⟩)
    (hHeartbeatNative : executeAfter ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩=
      executeBefore ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩) :
    ErrorHeartbeatInputs executeAfter owned large fsBase d caller stop heartbeatPC := by
  refine {
    available := inputs.available
    runtime := inputs.runtime
    pc := inputs.pc
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCallSlot := inputs.oldCallSlot
    canary := inputs.canary
    hargs := ?_
    hcall := ?_
    hruntime := ?_
    hguard := ?_
    hwords := ?_
    hload := ?_
    hcheck := ?_
    hreturn := ?_
    hcArgs := inputs.hcArgs
    hcCall := inputs.hcCall
    hcGuard := inputs.hcGuard
    hcWords := inputs.hcWords
    hcEpilogue := inputs.hcEpilogue
    hGuardOwned := inputs.hGuardOwned
    hWordsOwned := inputs.hWordsOwned
    hEpilogueOwned := inputs.hEpilogueOwned
    hStackOwned := inputs.hStackOwned
    hTlsOwned := inputs.hTlsOwned
    hCanaryOwned := inputs.hCanaryOwned
    hStackSeparate := inputs.hStackSeparate
    ht := inputs.ht
    hsArgs := inputs.hsArgs
    hsCall := inputs.hsCall
    hsEntry := inputs.hsEntry
    hsGuard := inputs.hsGuard
    hsWords := inputs.hsWords
    hsEpilogue := inputs.hsEpilogue
    hslot := inputs.hslot
    halign := inputs.halign
    hcontract := inputs.hcontract
    hStack := inputs.hStack
    hTls := inputs.hTls
    hCanary := inputs.hCanary
    heartbeatEntry := inputs.heartbeatEntry
    ha := inputs.ha
    hb := inputs.hb
    hc := inputs.hc
    hz := inputs.hz
    live := inputs.live
    heartbeatAvailable := inputs.heartbeatAvailable
    heartbeatRuntime := inputs.heartbeatRuntime
    hPC := inputs.hPC
    hHeartbeatCode := ?_
    hHeartbeatRuntime := ?_
    hcHeartbeat := inputs.hcHeartbeat
    htHeartbeat := inputs.htHeartbeat
    hsHeartbeat := inputs.hsHeartbeat
    hsHeartbeatEntry := inputs.hsHeartbeatEntry
    hHeartbeatAvailable := inputs.hHeartbeatAvailable
    hHeartbeatContract := inputs.hHeartbeatContract
    hArgsOwned := inputs.hArgsOwned
    hCallOwned := inputs.hCallOwned
    hLiveSlot := inputs.hLiveSlot
    hAllocAvailable := inputs.hAllocAvailable
  }
  · intro e hBytes
    have h := hWindow e 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact h.trans (inputs.hargs e hBytes)
  · intro e hBytes
    have h := hWindow e 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    exact h.trans (inputs.hcall e hBytes)
  · intro e
    exact (hAllocation e).trans (inputs.hruntime e)
  · intro e offset hOffset hBytes
    have small : 10+offset < 73 := by simp at hOffset; omega
    have h := hWindow e (10+offset) small
    have point : inputs.pc+.ofNat (10+offset)=(inputs.pc+5+5)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide]
    rw [point] at h
    exact h.trans (inputs.hguard e offset hOffset hBytes)
  · intro e offset hOffset hBytes
    have small : 19+offset < 73 := by simp at hOffset; omega
    have h := hWindow e (19+offset) small
    have point : inputs.pc+.ofNat (19+offset)=(inputs.pc+19)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 19 : Int64)=19 by rfl]
    rw [point] at h
    exact h.trans (inputs.hwords e offset hOffset hBytes)
  · intro e hBytes
    have h := hWindow e 36 (by decide)
    have point : inputs.pc+.ofNat 36=(inputs.pc+19)+17 := by
      simp only [Int64.add_assoc,show (19+17 : Int64)=Int64.ofNat 36 by decide]
    rw [point] at h
    exact h.trans (inputs.hload e hBytes)
  · intro e offset hOffset hBytes
    have small : 44+offset < 73 := by simp at hOffset; omega
    have h := hWindow e (44+offset) small
    have point : inputs.pc+.ofNat (44+offset)=(((inputs.pc+19)+17)+8)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (19+(17+8) : Int64)=Int64.ofNat 44 by decide]
    rw [point] at h
    exact h.trans (inputs.hcheck e offset hOffset hBytes)
  · intro e offset hOffset hBytes
    have small : 59+offset < 73 := by simp at hOffset; omega
    have h := hWindow e (59+offset) small
    have point : inputs.pc+.ofNat (59+offset)=(((inputs.pc+19)+17)+23)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (19+(17+23) : Int64)=Int64.ofNat 59 by decide]
    rw [point] at h
    exact h.trans (inputs.hreturn e offset hOffset hBytes)
  · exact hHeartbeat.trans inputs.hHeartbeatCode
  · exact hHeartbeatNative.trans inputs.hHeartbeatRuntime

/-- The fetched error IO suffix retains its representation in the composed header CPU. -/
def ErrorHeartbeatInputs.with_header_dispatch
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (base : Int64)
    (owned : BitVec 64 → Prop) (large : Bool) (d caller : MachineData) (stop heartbeatPC : Int64)
    (inputs : ErrorHeartbeatInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      owned large fsBase d caller stop heartbeatPC)
    (hArgsPC : inputs.pc=headerCopyClose false base+154)
    (hHeartbeatPC : heartbeatPC=headerCopyClose false base+149)
    (hAllocationPresent : native inputs.entry ≠ none)
    (hHeartbeatPresent : native inputs.heartbeatEntry ≠ none)
    (nativePreserved : ∀ state : MachineState, native state.pc ≠ none →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native) state=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) state) :
    ErrorHeartbeatInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base)
      isScalar isExternal native)) owned large fsBase d caller stop heartbeatPC := by
  refine inputs.retarget (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false base) (headerTiny false base) isScalar isExternal native))
    owned large fsBase d caller stop heartbeatPC ?_ ?_ ?_ ?_
  · intro e offset hOffset
    have h := headerCpu_close fsBase isScalar isExternal native base e (154+offset) (by omega)
    have point : headerCopyClose false base+.ofNat (154+offset)=inputs.pc+.ofNat offset := by
      simp only [hArgsPC,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 154 : Int64)=154 by rfl]
    simpa only [point] using h
  · intro e
    exact nativePreserved ⟨e,inputs.entry⟩ hAllocationPresent
  · have h := headerCpu_close fsBase isScalar isExternal native base d 149 (by decide)
    simpa only [hHeartbeatPC,show (Int64.ofNat 149 : Int64)=149 by rfl] using h
  · exact nativePreserved ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩ hHeartbeatPresent

end Mochi.Machine.Mmap

