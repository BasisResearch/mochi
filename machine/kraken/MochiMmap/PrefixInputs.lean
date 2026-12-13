import MochiMmap.MapInitWorld
import MochiMmap.FstatWorld
import MochiMmap.MallocPhase

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The original MapInitInputs physical data is retained when the emitted sites agree. -/
def MapInitInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64)
    (inputs : MapInitInputs cpuBefore owned large fsBase d pc size)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 21 →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩) :
    MapInitInputs cpuAfter owned large fsBase d pc size := by
  refine {
    old0 := inputs.old0
    old8 := inputs.old8
    code := ?_
    bytes := inputs.bytes
    codeOwned := inputs.codeOwned
    separate := inputs.separate
    sizeLoad := inputs.sizeLoad
    first := inputs.first
    second := inputs.second
  }

  · intro e offset member bytes
    have bound : offset < 21 := by simp at member; omega
    exact (hWindow e offset bound).trans (inputs.code e offset member bytes)


/-- The original FstatWorldInputs physical data is retained when the emitted sites agree. -/
def FstatWorldInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64) (fd : UInt32)
    (inputs : FstatWorldInputs cpuBefore owned large fsBase d pc size fd)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 13 →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩)
    (hRuntime : optionalCpuEngine cpuAfter ⟨nearCallData d (pc+5),inputs.entry⟩=optionalCpuEngine cpuBefore ⟨nearCallData d (pc+5),inputs.entry⟩) :
    FstatWorldInputs cpuAfter owned large fsBase d pc size fd := by
  refine {
    available := inputs.available
    live := inputs.live
    errnoAddress := inputs.errnoAddress
    runtime := inputs.runtime
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCall := inputs.oldCall
    callCode := ?_
    callBytes := inputs.callBytes
    runtimeCode := ?_
    target := inputs.target
    entryDistinct := inputs.entryDistinct
    slot := inputs.slot
    ready := inputs.ready
    aligned := inputs.aligned
    descriptor := inputs.descriptor
    contract := inputs.contract
    separate := inputs.separate
    resultOwned := inputs.resultOwned
    resultBytes := inputs.resultBytes
    resultCode := ?_
  }

  · have same := hWindow d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at same
    exact same.trans inputs.callCode
  · exact hRuntime.trans inputs.runtimeCode
  · intro e offset member bytes
    have bound : 5+offset < 13 := by simp at member; omega
    have same := hWindow e (5+offset) bound
    have point : pc+.ofNat (5+offset)=(pc+5)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 5 : Int64)=5 by rfl]
    rw [point] at same
    exact same.trans (inputs.resultCode e offset member bytes)


/-- The original MallocWorldInputs physical data is retained when the emitted sites agree. -/
def MallocWorldInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64)
    (inputs : MallocWorldInputs cpuBefore owned large fsBase d pc)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 22 →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩)
    (hRuntime : optionalCpuEngine cpuAfter ⟨nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5),inputs.entry⟩=optionalCpuEngine cpuBefore ⟨nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5),inputs.entry⟩) :
    MallocWorldInputs cpuAfter owned large fsBase d pc := by
  refine {
    available := inputs.available
    live := inputs.live
    runtime := inputs.runtime
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCall := inputs.oldCall
    argsCode := ?_
    argsBytes := inputs.argsBytes
    callCode := ?_
    callBytes := inputs.callBytes
    runtimeCode := ?_
    target := inputs.target
    entryDistinct := inputs.entryDistinct
    slot := inputs.slot
    ready := inputs.ready
    aligned := inputs.aligned
    contract := inputs.contract
    separate := inputs.separate
    resultOwned := inputs.resultOwned
    resultBytes := inputs.resultBytes
    resultCode := ?_
  }

  · have same := hWindow d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at same
    exact same.trans inputs.argsCode
  · have same := hWindow {d with regs := {d.regs with rdi := 32}} 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at same
    exact same.trans inputs.callCode
  · exact hRuntime.trans inputs.runtimeCode
  · intro e offset member bytes
    have bound : 10+offset < 22 := by simp at member; omega
    have same := hWindow e (10+offset) bound
    have point : pc+.ofNat (10+offset)=((pc+5)+5)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide]
    rw [point] at same
    exact same.trans (inputs.resultCode e offset member bytes)

end Mochi.Machine.Mmap

