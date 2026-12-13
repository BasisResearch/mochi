import MochiMmap.FstatPhase
import MochiMmap.StatPrepare

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Physical code for the two emitted descriptor/stat-buffer argument moves. -/
structure StatPrepareInputs (cpuStep : MachineState → Option Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) where
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,if large then 5 else 3] →
    BytesAt e.dmem pc.toBitVec (statPrepareBytes large) →
    optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec (statPrepareBytes large)

/-- The actual arguments reach fstat with every external resource retained. -/
theorem StatPrepareInputs.prepare {World : Type}
    (cpuStep : MachineState → Option Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc : Int64) (inputs : StatPrepareInputs cpuStep large fsBase d pc)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=pc+.ofNat (if large then 7 else 5) ∧
        t.cpu.data=statPreparedData large d ∧ t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external (pc+.ofNat (if large then 7 else 5))
    (fun t => t.data=statPreparedData large d) 2 ⟨d,pc⟩ world
  apply stat_prepare_loaded (optionalCpuEngine cpuStep) large fsBase d pc _ 0 _ inputs.code inputs.bytes
  · intro off h
    apply code_offset_ne pc off (if large then 7 else 5) _ (by cases large <;> decide)
    cases large <;> simp at h ⊢ <;> omega
  · simp only [runsWith,ite_true]

/-- Actual preparation and complete physical fstat continuation resources. -/
structure FstatPreparedVexInputs
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  preparation : StatPrepareInputs cpuStep false fsBase d pc
  call : FstatVexInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase
    (statPreparedData false d) caller (pc+.ofNat (if false then 7 else 5)) stop size
    bytes fd classPointer rep path

/-- The descriptor/stat-buffer preparation and all later branches return to the caller. -/
theorem FstatPreparedVexInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : FstatPreparedVexInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hPrepare := inputs.preparation.prepare cpuStep false fsBase d pc external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hPrepare ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  exact inputs.call.complete cpuStep owned statOwned callOwned initOwned mmapOwned fsBase
    (statPreparedData false d) caller (pc+.ofNat (if false then 7 else 5)) stop size bytes fd classPointer rep path
    external world

/-- Actual preparation and complete physical fstat continuation resources. -/
structure FstatPreparedLegacyInputs
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  preparation : StatPrepareInputs cpuStep true fsBase d pc
  call : FstatLegacyInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase
    (statPreparedData true d) caller (pc+.ofNat (if true then 7 else 5)) stop size
    bytes fd classPointer rep path

/-- The descriptor/stat-buffer preparation and all later branches return to the caller. -/
theorem FstatPreparedLegacyInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (fd : UInt32) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : FstatPreparedLegacyInputs cpuStep owned statOwned callOwned initOwned mmapOwned fsBase d caller pc stop size
      bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hPrepare := inputs.preparation.prepare cpuStep true fsBase d pc external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hPrepare ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  exact inputs.call.complete cpuStep owned statOwned callOwned initOwned mmapOwned fsBase
    (statPreparedData true d) caller (pc+.ofNat (if true then 7 else 5)) stop size bytes fd classPointer rep path
    external world

end Mochi.Machine.Mmap
