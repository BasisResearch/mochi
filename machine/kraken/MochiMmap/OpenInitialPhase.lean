import MochiMmap.OpenInitial
import MochiMmap.OpenPhase

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Actual post-once code and the live Lean string tag for the first open attempt. -/
structure OpenInitialInputs (cpuStep : MachineState → Option Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) where
  initialCode : ∀ e : MachineData, ∀ off : Nat, off ∈ (if large then [0] else [0,4]) →
    BytesAt e.dmem pc.toBitVec (openInitialBytes large) →
    optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  tagCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
    BytesAt e.dmem (pc+.ofNat (if large then 46 else 45)).toBitVec (openTagBytes large) →
    optionalCpuEngine cpuStep ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat off⟩=
      stepWith (fetchG fsBase) ⟨e,(pc+.ofNat (if large then 46 else 45))+.ofNat off⟩
  initialBytes : BytesAt d.dmem pc.toBitVec (openInitialBytes large)
  tagBytes : BytesAt d.dmem (pc+.ofNat (if large then 46 else 45)).toBitVec (openTagBytes large)
  initialDistinct : ∀ off : Nat, off ∈ (if large then [0] else [0,4]) → pc+.ofNat off ≠ pc+8
  tagDistinct : ∀ off : Nat, off ∈ [0,4] → (pc+.ofNat (if large then 46 else 45))+.ofNat off ≠ pc+8
  stringTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1=some 249

/-- The fetched first-attempt tag and argument-pointer preparation preserve the world. -/
theorem OpenInitialInputs.start {World : Type}
    (cpuStep : MachineState → Option Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc : Int64) (inputs : OpenInitialInputs cpuStep large fsBase d pc)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=pc+8 ∧
        t.cpu.data={openInitialData large d with status := ⟨false,true,false,true,false,false⟩} ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external (pc+8)
    (fun t => t.data={openInitialData large d with status := ⟨false,true,false,true,false,false⟩})
    (0+(if large then 3 else 4)) ⟨d,pc⟩ world
  apply open_initial_loaded (optionalCpuEngine cpuStep) large fsBase d pc (pc+8) 0 _
    inputs.initialCode inputs.tagCode inputs.initialBytes inputs.tagBytes inputs.initialDistinct inputs.tagDistinct
    inputs.stringTag
  simp only [runsWith,ite_true]

/-- The exact first-attempt state connects post-once code to the complete retry/return proof. -/
structure OpenInitialVexPhaseInputs
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  preparation : OpenInitialInputs ctx.cpuStep ctx.large ctx.fsBase d pc
  loopPC : ctx.pc=pc+8
  initial : ctx.initial={openInitialData ctx.large d with status := ⟨false,true,false,true,false,false⟩}
  phase : OpenPhaseVexInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path

/-- All actual code after pthread_once returns the exact represented constructor result. -/
theorem OpenInitialVexPhaseInputs.complete
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenInitialVexPhaseInputs ctx owned statOwned callOwned initOwned mmapOwned d caller pc errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (hPrefix : ctx.stream.InterruptedPrefix n) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) ⟨⟨d,pc⟩,ctx.stream⟩ := by
  have hStart := inputs.preparation.start ctx.cpuStep ctx.large ctx.fsBase d pc ctx.external ctx.stream
  refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hStart ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  have hTail := inputs.phase.complete ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n hPrefix
  have hMemory : ctx.initial.dmem=d.dmem := by
    rw [inputs.initial]
    cases ctx.large <;> rfl
  rw [hMemory] at hTail
  simpa only [inputs.loopPC,inputs.initial] using hTail

/-- The exact first-attempt state connects post-once code to the complete retry/return proof. -/
structure OpenInitialLegacyPhaseInputs
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  preparation : OpenInitialInputs ctx.cpuStep ctx.large ctx.fsBase d pc
  loopPC : ctx.pc=pc+8
  initial : ctx.initial={openInitialData ctx.large d with status := ⟨false,true,false,true,false,false⟩}
  phase : OpenPhaseLegacyInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path

/-- All actual code after pthread_once returns the exact represented constructor result. -/
theorem OpenInitialLegacyPhaseInputs.complete
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenInitialLegacyPhaseInputs ctx owned statOwned callOwned initOwned mmapOwned d caller pc errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (hPrefix : ctx.stream.InterruptedPrefix n) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned d.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) ⟨⟨d,pc⟩,ctx.stream⟩ := by
  have hStart := inputs.preparation.start ctx.cpuStep ctx.large ctx.fsBase d pc ctx.external ctx.stream
  refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hStart ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  have hTail := inputs.phase.complete ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n hPrefix
  have hMemory : ctx.initial.dmem=d.dmem := by
    rw [inputs.initial]
    cases ctx.large <;> rfl
  rw [hMemory] at hTail
  simpa only [inputs.loopPC,inputs.initial] using hTail


/-- The post-once entry is safe for every response stream, including infinite EINTR. -/
theorem OpenInitialVexPhaseInputs.safe
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenInitialVexPhaseInputs ctx owned statOwned callOwned initOwned mmapOwned d caller pc errorPC stop size
      bytes classPointer rep path) (count : Nat) :
    safePrefix (worldWithCpu ctx.cpuStep ctx.external) (fun t => t.cpu.pc=stop) count
      ⟨⟨d,pc⟩,ctx.stream⟩ := by
  have hStart := inputs.preparation.start ctx.cpuStep ctx.large ctx.fsBase d pc ctx.external ctx.stream
  apply eventually_safePrefix hStart
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  have hSafe := inputs.phase.safe ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path count
  simpa only [inputs.loopPC,inputs.initial] using hSafe

/-- The post-once entry is safe for every response stream, including infinite EINTR. -/
theorem OpenInitialLegacyPhaseInputs.safe
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (d caller : MachineData) (pc errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenInitialLegacyPhaseInputs ctx owned statOwned callOwned initOwned mmapOwned d caller pc errorPC stop size
      bytes classPointer rep path) (count : Nat) :
    safePrefix (worldWithCpu ctx.cpuStep ctx.external) (fun t => t.cpu.pc=stop) count
      ⟨⟨d,pc⟩,ctx.stream⟩ := by
  have hStart := inputs.preparation.start ctx.cpuStep ctx.large ctx.fsBase d pc ctx.external ctx.stream
  apply eventually_safePrefix hStart
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hData,hw⟩
  dsimp only at hPC hData hw
  subst e w nextPC
  have hSafe := inputs.phase.safe ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path count
  simpa only [inputs.loopPC,inputs.initial] using hSafe

end Mochi.Machine.Mmap
