import MochiMmap.ExternalAllocInputs
import MochiMmap.CloseIOSuccess

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The existing external-object wrapper transfers across agreeing fetched C and native sites. -/
def ExternalVexInputs.retarget
    (executeBefore executeAfter : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ExternalVexInputs executeBefore owned fsBase d caller classPointer mapped size byte pc stop)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 51 →
      executeAfter ⟨e,pc+.ofNat offset⟩=executeBefore ⟨e,pc+.ofNat offset⟩)
    (hRuntime : executeAfter ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),inputs.entry⟩=
      executeBefore ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),inputs.entry⟩)
    (contexts : ∀ e : MachineData, ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishInputs executeAfter owned false fsBase d e caller classPointer d.regs.r13 mapped size byte stop (pc+51)) :
    ExternalVexInputs executeAfter owned fsBase d caller classPointer mapped size byte pc stop := by
  refine {
    available := inputs.available
    runtime := inputs.runtime
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCallSlot := inputs.oldCallSlot
    hargs := ?_
    hcall := ?_
    hruntime := ?_
    hguard := ?_
    hcArgs := inputs.hcArgs
    hcCall := inputs.hcCall
    hcGuard := inputs.hcGuard
    hGuardOwned := inputs.hGuardOwned
    hStackSeparate := inputs.hStackSeparate
    ht := inputs.ht
    hsArgs := inputs.hsArgs
    hsCall := inputs.hsCall
    hsEntry := inputs.hsEntry
    hsGuard := inputs.hsGuard
    hslot := inputs.hslot
    havailable := inputs.havailable
    halign := inputs.halign
    hcontract := inputs.hcontract
    hwrap := ?_
    hcWrap := inputs.hcWrap
    hWrapOwned := inputs.hWrapOwned
    hsWrap := inputs.hsWrap
    hSize := inputs.hSize
    hPointer := inputs.hPointer
    hHeader := inputs.hHeader
    hPayload := inputs.hPayload
    hNativeOwned := inputs.hNativeOwned
    hPayloadOwned := inputs.hPayloadOwned
    contexts := contexts
  }
  · have h := hWindow d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact h.trans inputs.hargs
  · have h := hWindow (objectAllocArgsData true d) 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    exact h.trans inputs.hcall
  · exact hRuntime.trans inputs.hruntime
  · intro e offset hOffset hBytes
    have hSmall : 10+offset < 51 := by simp at hOffset; omega
    have h := hWindow e (10+offset) hSmall
    have hPoint : pc+.ofNat (10+offset)=(pc+5+5)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide]
    rw [hPoint] at h
    exact h.trans (inputs.hguard e offset hOffset hBytes)
  · intro e offset hOffset hBytes
    have hSmall : 22+offset < 51 := by simp at hOffset; omega
    have h := hWindow e (22+offset) hSmall
    have hPoint : pc+.ofNat (22+offset)=(pc+22)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 22 : Int64)=22 by rfl]
    rw [hPoint] at h
    exact h.trans (inputs.hwrap e offset hOffset hBytes)

end Mochi.Machine.Mmap


namespace Mochi.Machine.Mmap

/-- Decoder composition preserves the existing suffix under site agreement. -/
def HeartbeatVexInputs.retarget
    (executeBefore executeAfter : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : HeartbeatVexInputs executeBefore owned fsBase d caller classPointer mapped size byte pc stop)
    (hCode : executeAfter ⟨d,pc⟩=executeBefore ⟨d,pc⟩)
    (hRuntime : executeAfter ⟨nearCallData d (pc+5),inputs.entry⟩=executeBefore ⟨nearCallData d (pc+5),inputs.entry⟩)
    (contexts : ∀ e, OpenLoopFrame owned d e → inputs.live e →
      ExternalVexInputs executeAfter owned fsBase e caller classPointer mapped size byte (pc+5) stop)
    : HeartbeatVexInputs executeAfter owned fsBase d caller classPointer mapped size byte pc stop := by
  refine {
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCall := inputs.oldCall
    live := inputs.live
    available := inputs.available
    runtime := inputs.runtime
    code := ?_
    runtimeCode := ?_
    bytes := inputs.bytes
    target := inputs.target
    callDistinct := inputs.callDistinct
    entryDistinct := inputs.entryDistinct
    slot := inputs.slot
    ready := inputs.ready
    aligned := inputs.aligned
    contract := inputs.contract
    separate := inputs.separate
    contexts := contexts
  }
  · exact hCode.trans inputs.code
  · exact hRuntime.trans inputs.runtimeCode

/-- Decoder composition preserves the existing suffix under site agreement. -/
def ClassVexInputs.retarget
    (executeBefore executeAfter : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ClassVexInputs executeBefore owned fsBase d caller classPointer mapped size byte pc stop)
    (hCode : executeAfter ⟨d,pc⟩=executeBefore ⟨d,pc⟩)
    (heartbeat : HeartbeatVexInputs executeAfter owned fsBase {d with regs := {d.regs with rbp := classPointer}}
      caller classPointer mapped size byte (pc+7) stop)
    : ClassVexInputs executeAfter owned fsBase d caller classPointer mapped size byte pc stop := by
  refine {
    slot := inputs.slot
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    code := ?_
    bytes := inputs.bytes
    target := inputs.target
    distinct := inputs.distinct
    globalWord := inputs.globalWord
    heartbeat := heartbeat
  }
  · exact hCode.trans inputs.code

/-- Decoder composition preserves the existing suffix under site agreement. -/
def CloseVexInputs.retarget
    (executeBefore executeAfter : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (classPointer mapped size : UInt64)
    (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : CloseVexInputs executeBefore owned fsBase d caller classPointer mapped size byte pc stop)
    (hArgs : executeAfter ⟨d,pc⟩=executeBefore ⟨d,pc⟩)
    (hCall : executeAfter ⟨closeArgsData d,pc+2⟩=executeBefore ⟨closeArgsData d,pc+2⟩)
    (hRuntime : executeAfter ⟨nearCallData (closeArgsData d) ((pc+2)+5),inputs.entry⟩=
      executeBefore ⟨nearCallData (closeArgsData d) ((pc+2)+5),inputs.entry⟩)
    (contexts : ∀ e, OpenLoopFrame owned d e → inputs.live e →
      ClassVexInputs executeAfter owned fsBase e caller classPointer mapped size byte (pc+7) stop)
    : CloseVexInputs executeAfter owned fsBase d caller classPointer mapped size byte pc stop := by
  refine {
    available := inputs.available
    live := inputs.live
    fd := inputs.fd
    runtime := inputs.runtime
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCall := inputs.oldCall
    argsCode := ?_
    callCode := ?_
    runtimeCode := ?_
    argsBytes := inputs.argsBytes
    callBytes := inputs.callBytes
    target := inputs.target
    argsDistinct := inputs.argsDistinct
    callDistinct := inputs.callDistinct
    entryDistinct := inputs.entryDistinct
    slot := inputs.slot
    ready := inputs.ready
    aligned := inputs.aligned
    descriptor := inputs.descriptor
    contract := inputs.contract
    separate := inputs.separate
    contexts := contexts
  }
  · exact hArgs.trans inputs.argsCode
  · exact hCall.trans inputs.callCode
  · exact hRuntime.trans inputs.runtimeCode

end Mochi.Machine.Mmap

