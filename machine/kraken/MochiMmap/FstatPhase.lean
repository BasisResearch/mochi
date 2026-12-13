import MochiMmap.FstatWorld

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Both fstat outcomes supply physical native resources for their emitted continuations. -/
structure FstatVexInputs
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : FstatWorldInputs cpuStep statOwned false fsBase d pc size fd
  callerInclude : ∀ p, owned p → statOwned p
  succeeded : ∀ e af,
    FstatReturn statOwned call.live call.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
    e.regs.rax.toBitVec.take 32=0#32 →
    Mem.loadInt e.dmem ((nearCallData d (pc+5)).regs.rsi.toBitVec+48#64) 8=some (size.toNat : Int) →
    MallocVexInputs cpuStep owned callOwned initOwned mmapOwned fsBase (statDecisionData e af) caller
      ((pc+5)+8) stop size bytes fd classPointer rep path
  failed : ∀ e af (number : UInt32),
    FstatReturn statOwned call.live call.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
    e.regs.rax.toBitVec.take 32=0xffffffff#32 →
    0 < number.toNat → number.toNat < 2^31 →
    Mem.loadInt e.dmem call.errnoAddress.toBitVec 4=some (number.toNat : Int) →
    StatErrorIOInputs (optionalCpuEngine cpuStep) owned false fsBase (statDecisionData e af) caller
      (statResultTarget false (pc+5)) stop rep fd number path

/-- Both fstat branches execute through the original represented IO return. -/
theorem FstatVexInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : FstatVexInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep statOwned false fsBase d pc size fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  rcases hReturn.outcome with ⟨hZero,hSize⟩ | ⟨hFailed,number,hPositive,hSigned,hErrno⟩
  · change e.regs.rax.toBitVec.take 32=0#32 at hZero
    have hNext : nextPC=(pc+5)+8 := by simpa only [hZero,beq_self_eq_true,ite_true] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.succeeded e af hReturn hZero hSize).complete cpuStep owned callOwned initOwned mmapOwned fsBase
      (statDecisionData e af) caller ((pc+5)+8) stop size bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,⟨map,hResult⟩,hw⟩
    exact ⟨hp,⟨map,hResult.memory_frame callerFrame⟩,hw⟩
  · change e.regs.rax.toBitVec.take 32=0xffffffff#32 at hFailed
    have hNext : nextPC=statResultTarget false (pc+5) := by
      simpa only [hFailed,show (0xffffffff#32 == 0#32)=false by decide,Bool.false_eq_true,ite_false] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.failed e af number hReturn hFailed hPositive hSigned hErrno).complete
      (optionalCpuEngine cpuStep) owned false fsBase (statDecisionData e af) caller
      (statResultTarget false (pc+5)) stop rep fd number path
    have hWorld := runsWith_optional_world cpuStep external stop _ 30
      ⟨statDecisionData e af,statResultTarget false (pc+5)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hp,⟨0,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame callerFrame,hRep⟩⟩,hw⟩

/-- Both fstat outcomes supply physical native resources for their emitted continuations. -/
structure FstatLegacyInputs
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : FstatWorldInputs cpuStep statOwned true fsBase d pc size fd
  callerInclude : ∀ p, owned p → statOwned p
  succeeded : ∀ e af,
    FstatReturn statOwned call.live call.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
    e.regs.rax.toBitVec.take 32=0#32 →
    Mem.loadInt e.dmem ((nearCallData d (pc+5)).regs.rsi.toBitVec+48#64) 8=some (size.toNat : Int) →
    MallocLegacyInputs cpuStep owned callOwned initOwned mmapOwned fsBase (statDecisionData e af) caller
      ((pc+5)+8) stop size bytes fd classPointer rep path
  failed : ∀ e af (number : UInt32),
    FstatReturn statOwned call.live call.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ →
    e.regs.rax.toBitVec.take 32=0xffffffff#32 →
    0 < number.toNat → number.toNat < 2^31 →
    Mem.loadInt e.dmem call.errnoAddress.toBitVec 4=some (number.toNat : Int) →
    StatErrorIOInputs (optionalCpuEngine cpuStep) owned true fsBase (statDecisionData e af) caller
      (statResultTarget true (pc+5)) stop rep fd number path

/-- Both fstat branches execute through the original represented IO return. -/
theorem FstatLegacyInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : FstatLegacyInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep statOwned true fsBase d pc size fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (statDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  rcases hReturn.outcome with ⟨hZero,hSize⟩ | ⟨hFailed,number,hPositive,hSigned,hErrno⟩
  · change e.regs.rax.toBitVec.take 32=0#32 at hZero
    have hNext : nextPC=(pc+5)+8 := by simpa only [hZero,beq_self_eq_true,ite_true] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.succeeded e af hReturn hZero hSize).complete cpuStep owned callOwned initOwned mmapOwned fsBase
      (statDecisionData e af) caller ((pc+5)+8) stop size bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,⟨map,hResult⟩,hw⟩
    exact ⟨hp,⟨map,hResult.memory_frame callerFrame⟩,hw⟩
  · change e.regs.rax.toBitVec.take 32=0xffffffff#32 at hFailed
    have hNext : nextPC=statResultTarget true (pc+5) := by
      simpa only [hFailed,show (0xffffffff#32 == 0#32)=false by decide,Bool.false_eq_true,ite_false] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.failed e af number hReturn hFailed hPositive hSigned hErrno).complete
      (optionalCpuEngine cpuStep) owned true fsBase (statDecisionData e af) caller
      (statResultTarget true (pc+5)) stop rep fd number path
    have hWorld := runsWith_optional_world cpuStep external stop _ 30
      ⟨statDecisionData e af,statResultTarget true (pc+5)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hp,⟨0,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame callerFrame,hRep⟩⟩,hw⟩

end Mochi.Machine.Mmap
