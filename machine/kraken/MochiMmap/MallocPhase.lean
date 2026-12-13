import MochiMmap.MallocCode
import MochiMmap.MallocRuntime
import MochiMmap.MapInitWorld

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Exact data after the emitted pointer save and null test. -/
def mallocDecisionData (d : MachineData) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with r13 := d.regs.rax }
    status := StatusFlags.from_result d.regs.rax.toBitVec ⟨false,af,false⟩ }

/-- Every instruction precedes either actual malloc successor boundary. -/
theorem malloc_result_outside (large failed : Bool) (pc : Int64) (off : Nat)
    (h : off ∈ [0,3,6]) :
    pc+Int64.ofNat off ≠ if failed then mallocResultTarget large pc else pc+12 := by
  cases failed with
  | false =>
    simpa only [Bool.false_eq_true,ite_false,show (Int64.ofNat 12 : Int64)=12 by rfl] using
      code_offset_ne pc off 12 (by simp at h; omega) (by decide)
  | true =>
    cases large with
    | false =>
      simpa only [mallocResultTarget,Bool.false_eq_true,ite_false,ite_true] using
        code_offset_ne pc off 526 (by simp at h; omega) (by decide)
    | true =>
      simpa only [mallocResultTarget,ite_true] using
        code_offset_ne pc off 532 (by simp at h; omega) (by decide)

/-- Concrete code and standard native ABI resources for both malloc outcomes. -/
structure MallocWorldInputs (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) where
  available : MachineData → Prop
  live : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  argsCode : optionalCpuEngine cpuStep ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  argsBytes : BytesAt d.dmem pc.toBitVec mallocArgsBytes
  callCode : optionalCpuEngine cpuStep ⟨{d with regs := {d.regs with rdi := 32}},pc+5⟩=
    stepWith fetchF ⟨{d with regs := {d.regs with rdi := 32}},pc+5⟩
  callBytes : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z]
  runtimeCode : optionalCpuEngine cpuStep
    ⟨nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5),entry⟩=
    runtime ⟨nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5),entry⟩
  target : entry=(pc+5)+5+rel32Offset a b c z
  entryDistinct : entry ≠ (pc+5)+5
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5))
  aligned : (nearCallData d ((pc+5)+5)).regs.rsp.toNat % 16=8
  contract : MallocContract owned available live entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  resultOwned : ∀ i, i < 12 → owned (((pc+5)+5).toBitVec+BitVec.ofNat 64 i)
  resultBytes : BytesAt d.dmem ((pc+5)+5).toBitVec (mallocResultBytes large)
  resultCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
    BytesAt e.dmem ((pc+5)+5).toBitVec (mallocResultBytes large) →
    optionalCpuEngine cpuStep ⟨e,((pc+5)+5)+.ofNat off⟩=
      stepWith (fetchG fsBase) ⟨e,((pc+5)+5)+.ofNat off⟩

/-- The actual thirty-two-byte allocation argument, CALL and null decision
retain all native outcomes and the external state. -/
theorem MallocWorldInputs.classify {World : Type}
    (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64)
    (inputs : MallocWorldInputs cpuStep owned large fsBase d pc)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ e af,
        t.cpu.data=mallocDecisionData e af ∧
        t.cpu.pc=(if e.regs.rax.toBitVec == 0#64 then mallocResultTarget large ((pc+5)+5)
          else ((pc+5)+5)+12) ∧
        MallocReturn owned inputs.live
          (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ ∧
        (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  let arg := {d with regs := {d.regs with rdi := 32}}
  have hArgs : runsWith (optionalCpuEngine cpuStep) (pc+5) (fun t => t.data=arg) 1 ⟨d,pc⟩ := by
    apply malloc_args_loaded (optionalCpuEngine cpuStep) fsBase d pc (pc+5) 0 _
      inputs.argsCode inputs.argsBytes
      (by simpa only [Int64.add_zero,show (Int64.ofNat 0 : Int64)=0 by rfl,
        show (Int64.ofNat 5 : Int64)=5 by rfl] using code_offset_ne pc 0 5 (by decide) (by decide))
    simp only [runsWith,ite_true]
    rfl
  have hBefore := runsWith_optional_world cpuStep external (pc+5) _ 1 ⟨d,pc⟩ world hArgs
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hBefore ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  have hCall : runsWith (optionalCpuEngine cpuStep) ((pc+5)+5)
      (MallocReturn owned inputs.live (nearCallData arg ((pc+5)+5))) 2 ⟨arg,pc+5⟩ := by
    apply malloc_call_loaded (optionalCpuEngine cpuStep) owned inputs.available inputs.live
      inputs.runtime arg (pc+5) inputs.entry ((pc+5)+5) inputs.a inputs.b inputs.c inputs.z
      inputs.oldCall 0 _ inputs.callCode inputs.runtimeCode inputs.callBytes inputs.target
      (by simpa only [Int64.add_zero,show (Int64.ofNat 0 : Int64)=0 by rfl,
        show (Int64.ofNat 5 : Int64)=5 by rfl] using code_offset_ne (pc+5) 0 5 (by decide) (by decide))
      inputs.entryDistinct inputs.slot inputs.ready inputs.aligned inputs.contract
    intro t hp hReturn
    simpa only [runsWith,hp,ite_true] using hReturn
  have hCalled := runsWith_optional_world cpuStep external ((pc+5)+5) _ 2 ⟨arg,pc+5⟩ world hCall
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCalled ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hReturn,hw⟩
  dsimp only at hPC hReturn hw
  subst w nextPC
  have nearFrame := nearCallData_memory owned arg ((pc+5)+5) inputs.separate
  have frame : ∀ p, owned p → e.dmem.get? p=d.dmem.get? p :=
    fun p hp => (hReturn.memory p hp).trans (nearFrame p hp)
  have hBytes : BytesAt e.dmem ((pc+5)+5).toBitVec (mallocResultBytes large) :=
    bytesAt_frame frame (fun i hi => inputs.resultOwned i (by simpa [mallocResultBytes] using hi)) inputs.resultBytes
  have hDecision : runsWith (optionalCpuEngine cpuStep)
      (if e.regs.rax.toBitVec == 0#64 then mallocResultTarget large ((pc+5)+5) else ((pc+5)+5)+12)
      (fun t => ∃ af, t.data=mallocDecisionData e af) 3 ⟨e,(pc+5)+5⟩ := by
    apply malloc_result_loaded (optionalCpuEngine cpuStep) large fsBase e ((pc+5)+5) _ 0 _
      inputs.resultCode hBytes (fun off h => malloc_result_outside large _ ((pc+5)+5) off h)
    intro af
    simp only [runsWith,ite_true]
    exact ⟨af,rfl⟩
  have hDecided := runsWith_optional_world cpuStep external _ _ 3 ⟨e,(pc+5)+5⟩ world hDecision
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hDecided
  intro t ht
  rcases ht with ⟨hp,⟨af,hData⟩,hw⟩
  exact ⟨e,af,hData,hp,hReturn,frame,hw⟩


/-- Native allocation results supply physical resources for both complete C branches. -/
structure MallocVexInputs
    (cpuStep : MachineState → Option Effects) (owned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : MallocWorldInputs cpuStep callOwned false fsBase d pc
  callerInclude : ∀ p, owned p → callOwned p
  allocated : ∀ e af,
    MallocReturn callOwned call.live
      (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
    e.regs.rax ≠ 0 →
    MapInitVexInputs cpuStep owned initOwned mmapOwned fsBase (mallocDecisionData e af) caller
      (((pc+5)+5)+12) stop size bytes fd classPointer rep path
  failed : ∀ e af,
    MallocReturn callOwned call.live
      (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
    e.regs.rax=0 →
    NoMemoryCloseIOInputs (optionalCpuEngine cpuStep) owned false fsBase (mallocDecisionData e af) caller
      (mallocResultTarget false ((pc+5)+5)) stop rep path

/-- Both actual allocation outcomes return the represented mapping or exact ENOMEM. -/
theorem MallocVexInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MallocVexInputs cpuStep owned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep callOwned false fsBase d pc external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  by_cases hZero : e.regs.rax=0
  · have hNext : nextPC=mallocResultTarget false ((pc+5)+5) := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.failed e af hReturn hZero).complete (optionalCpuEngine cpuStep) owned false
      fsBase (mallocDecisionData e af) caller (mallocResultTarget false ((pc+5)+5)) stop rep path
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
    have hTail := (inputs.allocated e af hReturn hZero).complete cpuStep owned initOwned mmapOwned fsBase
      (mallocDecisionData e af) caller (((pc+5)+5)+12) stop size bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,⟨e.regs.rax,hResult.memory_frame callerFrame⟩,hw⟩

/-- Native allocation results supply physical resources for both complete C branches. -/
structure MallocLegacyInputs
    (cpuStep : MachineState → Option Effects) (owned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : MallocWorldInputs cpuStep callOwned true fsBase d pc
  callerInclude : ∀ p, owned p → callOwned p
  allocated : ∀ e af,
    MallocReturn callOwned call.live
      (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
    e.regs.rax ≠ 0 →
    MapInitLegacyInputs cpuStep owned initOwned mmapOwned fsBase (mallocDecisionData e af) caller
      (((pc+5)+5)+12) stop size bytes fd classPointer rep path
  failed : ∀ e af,
    MallocReturn callOwned call.live
      (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5)) ⟨e,(pc+5)+5⟩ →
    e.regs.rax=0 →
    NoMemoryCloseIOInputs (optionalCpuEngine cpuStep) owned true fsBase (mallocDecisionData e af) caller
      (mallocResultTarget true ((pc+5)+5)) stop rep path

/-- Both actual allocation outcomes return the represented mapping or exact ENOMEM. -/
theorem MallocLegacyInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MallocLegacyInputs cpuStep owned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep callOwned true fsBase d pc external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨next,nextPC⟩,w⟩
  rcases hs with ⟨e,af,hData,hPC,hReturn,frame,hw⟩
  dsimp only at hData hPC hReturn frame hw
  subst next w
  have callerFrame : ∀ p, owned p → (mallocDecisionData e af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  by_cases hZero : e.regs.rax=0
  · have hNext : nextPC=mallocResultTarget true ((pc+5)+5) := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.failed e af hReturn hZero).complete (optionalCpuEngine cpuStep) owned true
      fsBase (mallocDecisionData e af) caller (mallocResultTarget true ((pc+5)+5)) stop rep path
    have hWorld := runsWith_optional_world cpuStep external stop _ 28
      ⟨mallocDecisionData e af,mallocResultTarget true ((pc+5)+5)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hp,⟨0,Or.inr ⟨value,12,by decide,by decide,hIO.memory_frame callerFrame,hRep⟩⟩,hw⟩
  · have hNonzero : e.regs.rax.toBitVec ≠ 0#64 := fun h => hZero (UInt64.toBitVec_inj.mp h)
    have hNext : nextPC=((pc+5)+5)+12 := by simpa [hNonzero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.allocated e af hReturn hZero).complete cpuStep owned initOwned mmapOwned fsBase
      (mallocDecisionData e af) caller (((pc+5)+5)+12) stop size bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,⟨e.regs.rax,hResult.memory_frame callerFrame⟩,hw⟩

end Mochi.Machine.Mmap
