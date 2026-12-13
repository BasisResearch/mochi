import MochiMmap.MapAllocInit
import MochiMmap.MmapPhase

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Caller-memory preservation composes across every represented outcome. -/
theorem MmapPhaseResult.memory_frame
    {owned : BitVec 64 → Prop} {before middle : DataMem} {caller : MachineData}
    {classPointer map size : UInt64} {bytes : ByteArray}
    {rep : DataMem → UInt64 → UInt32 → UInt64 → Prop} {path : UInt64} {final : MachineState}
    (h : MmapPhaseResult owned middle caller classPointer map size bytes rep path final)
    (frame : ∀ p, owned p → middle.get? p=before.get? p) :
    MmapPhaseResult owned before caller classPointer map size bytes rep path final := by
  rcases h with ⟨object,payload,hMapped⟩ | ⟨value,number,hPositive,hSigned,hIO,hRep⟩
  · exact Or.inl ⟨object,payload,hMapped.memory_frame frame⟩
  · exact Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame frame,hRep⟩

/-- The initialized-map branch lies beyond every instruction of this block. -/
theorem map_alloc_init_outside (large empty : Bool) (pc : Int64) (off : Nat)
    (h : off ∈ [0,5,12,16,19]) :
    pc+Int64.ofNat off ≠ if empty then mapAllocInitTarget large pc else pc+21 := by
  cases empty with
  | false =>
    simpa only [Bool.false_eq_true,ite_false,show (Int64.ofNat 21 : Int64)=21 by rfl] using
      code_offset_ne pc off 21 (by simp at h; omega) (by decide)
  | true =>
    cases large with
    | false =>
      simpa only [mapAllocInitTarget,Bool.false_eq_true,ite_false,ite_true] using
        code_offset_ne pc off 112 (by simp at h; omega) (by decide)
    | true =>
      simpa only [mapAllocInitTarget,ite_true] using
        code_offset_ne pc off 110 (by simp at h; omega) (by decide)

/-- Physical resources for the actual size load, two stores and branch. -/
structure MapInitInputs (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64) where
  old0 : Int
  old8 : Int
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,12,16,19] →
    BytesAt e.dmem pc.toBitVec (mapAllocInitBytes large) →
    optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec (mapAllocInitBytes large)
  codeOwned : ∀ i, i < 21 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i
  sizeLoad : Mem.loadInt d.dmem
    (d.regs.rsp.toBitVec+BitVec.ofNat 64 (if large then 64 else 48)) 8=some (size.toNat : Int)
  first : Mem.loadInt d.dmem d.regs.rax.toBitVec 8=some old0
  second : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8=some old8

/-- Both actual struct stores and the size decision retain the external world. -/
theorem MapInitInputs.initialize {World : Type}
    (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64)
    (inputs : MapInitInputs cpuStep owned large fsBase d pc size)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=(if size.toBitVec == 0#64 then mapAllocInitTarget large pc else pc+21) ∧
        (∃ af, t.cpu.data=mapAllocatedData d size af ∧
          ∀ p, owned p → t.cpu.data.dmem.get? p=d.dmem.get? p) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external
    (if size.toBitVec == 0#64 then mapAllocInitTarget large pc else pc+21)
    (fun t => ∃ af, t.data=mapAllocatedData d size af ∧
      ∀ p, owned p → t.data.dmem.get? p=d.dmem.get? p) 5 ⟨d,pc⟩ world
  apply map_alloc_init_loaded (optionalCpuEngine cpuStep) owned large fsBase d pc _ size
    inputs.old0 inputs.old8 0 _ inputs.code inputs.bytes inputs.codeOwned inputs.separate
    (fun off h => map_alloc_init_outside large _ pc off h) inputs.sizeLoad inputs.first inputs.second
  intro af frame
  simp only [runsWith,ite_true]
  exact ⟨af,rfl,frame⟩

/-- Physical native resources for the empty and nonempty constructor branches. -/
structure MapInitVexInputs
    (cpuStep : MachineState → Option Effects) (owned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  init : MapInitInputs cpuStep initOwned false fsBase d pc size
  callerInclude : ∀ p, owned p → initOwned p
  empty : ∀ af, size.toBitVec=0#64 →
    (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
    CloseVexInputs (optionalCpuEngine cpuStep) owned fsBase (mapAllocatedData d size af) caller
      classPointer 0 size (fun i => bytes[i.toNat]?.getD 0) (mapAllocInitTarget false pc) stop
  mapped : ∀ af, size.toBitVec ≠ 0#64 →
    (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
    MmapVexPhaseInputs cpuStep owned mmapOwned fsBase (mapAllocatedData d size af) caller
      (pc+21) stop bytes fd classPointer rep path

/-- Empty files and both mmap outcomes return the precise represented IO result. -/
theorem MapInitVexInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MapInitVexInputs cpuStep owned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hInit := inputs.init.initialize cpuStep initOwned false fsBase d pc size external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hInit ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,⟨af,hData,frame⟩,hw⟩
  dsimp only at hPC hData frame hw
  subst e w
  have callerFrame : ∀ p, owned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  by_cases hZero : size.toBitVec=0#64
  · have hNext : nextPC=mapAllocInitTarget false pc := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.empty af hZero frame).complete (optionalCpuEngine cpuStep) owned fsBase
      (mapAllocatedData d size af) caller classPointer 0 size (fun i => bytes[i.toNat]?.getD 0)
      (mapAllocInitTarget false pc) stop
    have hWorld := runsWith_optional_world cpuStep external stop _ 37
      ⟨mapAllocatedData d size af,mapAllocInitTarget false pc⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨object,hObject⟩,hw⟩
    exact ⟨hp,Or.inl ⟨object,0,hObject.memory_frame callerFrame⟩,hw⟩
  · have hNext : nextPC=pc+21 := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.mapped af hZero frame).complete cpuStep owned mmapOwned fsBase
      (mapAllocatedData d size af) caller (pc+21) stop bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,hResult.memory_frame callerFrame,hw⟩

/-- Physical native resources for the empty and nonempty constructor branches. -/
structure MapInitLegacyInputs
    (cpuStep : MachineState → Option Effects) (owned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  init : MapInitInputs cpuStep initOwned true fsBase d pc size
  callerInclude : ∀ p, owned p → initOwned p
  empty : ∀ af, size.toBitVec=0#64 →
    (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
    CloseLegacyInputs (optionalCpuEngine cpuStep) owned fsBase (mapAllocatedData d size af) caller
      classPointer 0 size (fun i => bytes[i.toNat]?.getD 0) (mapAllocInitTarget true pc) stop
  mapped : ∀ af, size.toBitVec ≠ 0#64 →
    (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
    MmapLegacyPhaseInputs cpuStep owned mmapOwned fsBase (mapAllocatedData d size af) caller
      (pc+21) stop bytes fd classPointer rep path

/-- Empty files and both mmap outcomes return the precise represented IO result. -/
theorem MapInitLegacyInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MapInitLegacyInputs cpuStep owned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hInit := inputs.init.initialize cpuStep initOwned true fsBase d pc size external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hInit ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,⟨af,hData,frame⟩,hw⟩
  dsimp only at hPC hData frame hw
  subst e w
  have callerFrame : ∀ p, owned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (inputs.callerInclude p hp)
  by_cases hZero : size.toBitVec=0#64
  · have hNext : nextPC=mapAllocInitTarget true pc := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.empty af hZero frame).complete (optionalCpuEngine cpuStep) owned fsBase
      (mapAllocatedData d size af) caller classPointer 0 size (fun i => bytes[i.toNat]?.getD 0)
      (mapAllocInitTarget true pc) stop
    have hWorld := runsWith_optional_world cpuStep external stop _ 39
      ⟨mapAllocatedData d size af,mapAllocInitTarget true pc⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨object,hObject⟩,hw⟩
    exact ⟨hp,Or.inl ⟨object,0,hObject.memory_frame callerFrame⟩,hw⟩
  · have hNext : nextPC=pc+21 := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := (inputs.mapped af hZero frame).complete cpuStep owned mmapOwned fsBase
      (mapAllocatedData d size af) caller (pc+21) stop bytes fd classPointer rep path external world
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,hResult.memory_frame callerFrame,hw⟩

end Mochi.Machine.Mmap
