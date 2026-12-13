import MochiMmap.IOSuccess

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Decoder composition preserves an existing IO suffix when its actual sites agree. -/
def IOFinishInputs.retarget
    (executeBefore executeAfter : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (before d caller : MachineData) (classPointer map mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (stop heartbeatPC : Int64)
    (inputs : IOFinishInputs executeBefore owned large fsBase before d caller classPointer map mapped size byte stop heartbeatPC)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 38 →
      executeAfter ⟨e,inputs.pc+.ofNat offset⟩=executeBefore ⟨e,inputs.pc+.ofNat offset⟩)
    (hEpilogue : ∀ e : MachineData, ∀ offset, offset < 37 →
      executeAfter ⟨e,ioSuccessEpiloguePC large (inputs.pc+19)+.ofNat offset⟩=
        executeBefore ⟨e,ioSuccessEpiloguePC large (inputs.pc+19)+.ofNat offset⟩)
    (hAllocation : ∀ e : MachineData, executeAfter ⟨e,inputs.entry⟩=executeBefore ⟨e,inputs.entry⟩)
    (hHeartbeat : executeAfter ⟨d,heartbeatPC⟩=executeBefore ⟨d,heartbeatPC⟩)
    (hHeartbeatNative : executeAfter ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩=
      executeBefore ⟨nearCallData d (heartbeatPC+5),inputs.heartbeatEntry⟩) :
    IOFinishInputs executeAfter owned large fsBase before d caller classPointer map mapped size byte stop heartbeatPC := by
  refine {
    available := inputs.available
    runtime := inputs.runtime
    pc := inputs.pc
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    canary := inputs.canary
    heartbeatEntry := inputs.heartbeatEntry
    ha := inputs.ha
    hb := inputs.hb
    hc := inputs.hc
    hz := inputs.hz
    live := inputs.live
    heartbeatAvailable := inputs.heartbeatAvailable
    heartbeatRuntime := inputs.heartbeatRuntime
    hargs := ?_
    hcall := ?_
    hruntime := ?_
    hguard := ?_
    hwords := ?_
    hjump := ?_
    hload := ?_
    hcheck := ?_
    hreturn := ?_
    hcArgs := inputs.hcArgs
    hcCall := inputs.hcCall
    hcGuard := inputs.hcGuard
    hcWords := inputs.hcWords
    hcJump := inputs.hcJump
    hcEpilogue := inputs.hcEpilogue
    hGuardOwned := inputs.hGuardOwned
    hWordsOwned := inputs.hWordsOwned
    hJumpOwned := inputs.hJumpOwned
    hEpilogueOwned := inputs.hEpilogueOwned
    hStackOwned := inputs.hStackOwned
    hTlsOwned := inputs.hTlsOwned
    hCanaryOwned := inputs.hCanaryOwned
    ht := inputs.ht
    hsArgs := inputs.hsArgs
    hsCall := inputs.hsCall
    hsEntry := inputs.hsEntry
    hsGuard := inputs.hsGuard
    hsWords := inputs.hsWords
    hsJump := inputs.hsJump
    hsEpilogue := inputs.hsEpilogue
    halign := inputs.halign
    hcontract := inputs.hcontract
    hStack := inputs.hStack
    hTls := inputs.hTls
    hCanary := inputs.hCanary
    hNativeOwned := inputs.hNativeOwned
    hPayloadOwned := inputs.hPayloadOwned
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
    hOldSeparate := inputs.hOldSeparate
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
    have hSmall : 10+offset < 38 := by simp at hOffset; omega
    have h := hWindow e (10+offset) hSmall
    have hPoint : inputs.pc+.ofNat (10+offset)=(inputs.pc+5+5)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide]
    rw [hPoint] at h
    exact h.trans (inputs.hguard e offset hOffset hBytes)
  · intro e offset hOffset hBytes
    have hSmall : 19+offset < 38 := by simp at hOffset; omega
    have h := hWindow e (19+offset) hSmall
    have hPoint : inputs.pc+.ofNat (19+offset)=(inputs.pc+19)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 19 : Int64)=19 by rfl]
    rw [hPoint] at h
    exact h.trans (inputs.hwords e offset hOffset hBytes)
  · intro e hBytes
    have h := hWindow e 36 (by decide)
    have hPoint : inputs.pc+.ofNat 36=(inputs.pc+19)+17 := by
      simp only [Int64.add_assoc,show (19+17 : Int64)=Int64.ofNat 36 by decide]
    rw [hPoint] at h
    exact h.trans (inputs.hjump e hBytes)
  · intro e hBytes
    have h := hEpilogue e 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact h.trans (inputs.hload e hBytes)
  · intro e offset hOffset hBytes
    have hSmall : 8+offset < 37 := by simp at hOffset; omega
    have h := hEpilogue e (8+offset) hSmall
    have hPoint : ioSuccessEpiloguePC large (inputs.pc+19)+.ofNat (8+offset)=
        (ioSuccessEpiloguePC large (inputs.pc+19)+8)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 8 : Int64)=8 by rfl]
    rw [hPoint] at h
    exact h.trans (inputs.hcheck e offset hOffset hBytes)
  · intro e offset hOffset hBytes
    have hSmall : 23+offset < 37 := by simp at hOffset; omega
    have h := hEpilogue e (23+offset) hSmall
    have hPoint : ioSuccessEpiloguePC large (inputs.pc+19)+.ofNat (23+offset)=
        (ioSuccessEpiloguePC large (inputs.pc+19)+23)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 23 : Int64)=23 by rfl]
    rw [hPoint] at h
    exact h.trans (inputs.hreturn e offset hOffset hBytes)
  · exact hHeartbeat.trans inputs.hHeartbeatCode
  · exact hHeartbeatNative.trans inputs.hHeartbeatRuntime

end Mochi.Machine.Mmap

