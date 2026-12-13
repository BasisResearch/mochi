import MochiMmap.FstatPhase
import MochiMmap.MallocPhase

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical allocation continuations preserve the original represented result. -/
theorem MallocWorldInputs.complete_with_returns {World : Type}
    (cpuStep : MachineState → Option Effects) (owned callOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MallocWorldInputs cpuStep callOwned false fsBase d pc)
    (callerInclude : ∀ p, owned p → callOwned p)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (allocated : ∀ e af,
      MallocReturn callOwned inputs.live
        (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
      e.regs.rax ≠ 0 →
      Eventually (worldWithCpu cpuStep external)
        (fun final => final.cpu.pc=stop ∧
          MmapPhaseResult owned (mallocDecisionData e af).dmem caller classPointer e.regs.rax size bytes rep path final.cpu ∧
          final.world=world) ⟨⟨mallocDecisionData e af,((pc+5)+5)+12⟩,world⟩)
    (failed : ∀ e af,
      MallocReturn callOwned inputs.live
        (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
      e.regs.rax=0 →
      runsWith (optionalCpuEngine cpuStep) stop
        (fun final => ∃ value, IOObjectReturn owned (mallocDecisionData e af).dmem caller true value final ∧
          rep final.data.dmem value 12 path) 28 ⟨mallocDecisionData e af,mallocResultTarget false ((pc+5)+5)⟩) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.classify cpuStep callOwned false fsBase d pc external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (callerInclude p hp)
  by_cases hZero : e.regs.rax=0
  · have hNext : nextPC=mallocResultTarget false ((pc+5)+5) := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := failed e af hReturn hZero
    have hWorld := runsWith_optional_world cpuStep external stop _ 28
      ⟨mallocDecisionData e af,mallocResultTarget false ((pc+5)+5)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hp,⟨0,Or.inr ⟨value,12,by decide,by decide,hIO.memory_frame callerFrame,hRep⟩⟩,hw⟩
  · have hNonzero : e.regs.rax.toBitVec ≠ 0#64 := fun h => hZero (UInt64.toBitVec_inj.mp h)
    have hNext : nextPC=((pc+5)+5)+12 := by simpa [hNonzero] using hPC
    clear hPC
    subst nextPC
    have hTail := allocated e af hReturn hZero
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,⟨e.regs.rax,hResult.memory_frame callerFrame⟩,hw⟩


/-- Physical fstat continuations preserve both original represented outcomes. -/
theorem FstatWorldInputs.complete_with_returns {World : Type}
    (cpuStep : MachineState → Option Effects) (owned statOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : FstatWorldInputs cpuStep statOwned false fsBase d pc size fd)
    (callerInclude : ∀ p, owned p → statOwned p)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (succeeded : ∀ e af,
      FstatReturn statOwned inputs.live inputs.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
      e.regs.rax.toBitVec.take 32=0#32 →
      Mem.loadInt e.dmem ((nearCallData d (pc+5)).regs.rsi.toBitVec+48#64) 8=some (size.toNat : Int) →
      Eventually (worldWithCpu cpuStep external)
        (fun final => final.cpu.pc=stop ∧
          (∃ map, MmapPhaseResult owned (statDecisionData e af).dmem caller classPointer map size bytes rep path final.cpu) ∧
          final.world=world) ⟨⟨statDecisionData e af,(pc+5)+8⟩,world⟩)
    (failed : ∀ e af (number : UInt32),
      FstatReturn statOwned inputs.live inputs.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
      e.regs.rax.toBitVec.take 32=0xffffffff#32 → 0 < number.toNat → number.toNat < 2^31 →
      Mem.loadInt e.dmem inputs.errnoAddress.toBitVec 4=some (number.toNat : Int) →
      runsWith (optionalCpuEngine cpuStep) stop
        (fun final => ∃ value, IOObjectReturn owned (statDecisionData e af).dmem caller true value final ∧
          rep final.data.dmem value number path) 30 ⟨statDecisionData e af,statResultTarget false (pc+5)⟩) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.classify cpuStep statOwned false fsBase d pc size fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (callerInclude p hp)
  rcases hReturn.outcome with ⟨hZero,hSize⟩ | ⟨hFailed,number,hPositive,hSigned,hErrno⟩
  · change e.regs.rax.toBitVec.take 32=0#32 at hZero
    have hNext : nextPC=(pc+5)+8 := by simpa only [hZero,beq_self_eq_true,ite_true] using hPC
    clear hPC
    subst nextPC
    have hTail := succeeded e af hReturn hZero hSize
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,⟨map,hResult⟩,hw⟩
    exact ⟨hp,⟨map,hResult.memory_frame callerFrame⟩,hw⟩
  · change e.regs.rax.toBitVec.take 32=0xffffffff#32 at hFailed
    have hNext : nextPC=statResultTarget false (pc+5) := by
      simpa only [hFailed,show (0xffffffff#32 == 0#32)=false by decide,Bool.false_eq_true,ite_false] using hPC
    clear hPC
    subst nextPC
    have hTail := failed e af number hReturn hFailed hPositive hSigned hErrno
    have hWorld := runsWith_optional_world cpuStep external stop _ 30
      ⟨statDecisionData e af,statResultTarget false (pc+5)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hp,⟨0,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame callerFrame,hRep⟩⟩,hw⟩

end Mochi.Machine.Mmap

