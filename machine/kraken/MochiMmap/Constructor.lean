import MochiMmap.WorldWitness
import MochiMmap.OnceNative
import MochiMmap.OpenPrologueInputs
import MochiMmap.OpenInitialPhase

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Whole-entry physical resources, checked C continuations and native-only once glue. -/
structure ConstructorVexInputs
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  prologue : OpenPrologueInputs cpuStep owned saveOwned prepareOwned false fsBase caller
    base initEntry onceControl stop canary
  once : ∀ e, OpenEntryReady owned false fsBase caller initEntry onceControl stop canary e →
    OnceNativeInputs cpuStep external stream owned preserved preResources available runtime e (base+51) onceEntry
      initEntry foreachEntry finalizerEntry registerEntry slot callbackReturn onceLive shimPC
  afterContext : ∀ e classPointer, onceLive e classPointer → OpenRetryContext
  afterCpu : ∀ e classPointer hLive, (afterContext e classPointer hLive).cpuStep=cpuStep
  afterExternal : ∀ e classPointer hLive, (afterContext e classPointer hLive).external=external
  afterStream : ∀ e classPointer hLive, (afterContext e classPointer hLive).stream=stream
  afterInputs : ∀ e classPointer hLive,
    Mem.loadInt e.dmem slot.toBitVec 8=some classPointer.toNat →
    ExternalClassMemory e.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64 →
    OpenInitialVexPhaseInputs (afterContext e classPointer hLive) owned statOwned callOwned initOwned mmapOwned
      e caller ((base+51)+5) errorPC stop size bytes classPointer rep path

/-- The complete constructor reaches the precise represented IO return for
both once outcomes, every finite EINTR prefix and all later C branches. -/
theorem ConstructorVexInputs.enter
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorVexInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
 :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ e classPointer,
        OpenEntryReady owned false fsBase caller initEntry onceControl stop canary e ∧
        OpenLoopFrame owned e t.cpu.data ∧
        Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
        ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64 ∧
        onceLive t.cpu.data classPointer ∧ t.cpu.pc=(base+51)+5 ∧ t.world=stream)
      ⟨⟨caller,base⟩,stream⟩ := by
  have hPrologue := inputs.prologue.boundary cpuStep owned saveOwned prepareOwned false fsBase caller
    base initEntry onceControl stop canary external stream
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hPrologue ?_
  intro s hs
  rcases hs with ⟨hPC,hReady,hw⟩
  have hOnce := (inputs.once s.cpu.data hReady).complete cpuStep external stream owned preserved preResources
    available runtime s.cpu.data (base+51) onceEntry initEntry foreachEntry finalizerEntry registerEntry slot
    callbackReturn onceLive shimPC
  have hStart : Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=(base+51)+5 ∧
        OnceNativeReturn owned s.cpu.data slot foreachEntry finalizerEntry onceLive t.cpu ∧ t.world=stream) s := by
    rcases s with ⟨⟨e,nextPC⟩,w⟩
    dsimp only at hPC hw hOnce
    subst nextPC w
    exact hOnce
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hStart
  intro t ht
  rcases ht with ⟨hPC,⟨classPointer,hFrame,hGlobal,hClass,hLive⟩,hw⟩
  exact ⟨s.cpu.data,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩

/-- Responsive completion retains the exact represented constructor result. -/
theorem ConstructorVexInputs.complete
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorVexInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (n : Nat) (hPrefix : stream.InterruptedPrefix n) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=stream.skip (n+1)) ⟨⟨caller,base⟩,stream⟩ := by
  have hEnter := inputs.enter cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hEnter ?_
  intro t ht
  rcases ht with ⟨e,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩
  let ctx := inputs.afterContext t.cpu.data classPointer hLive
  have hPrefixNew : ctx.stream.InterruptedPrefix n := by
    simpa only [ctx,inputs.afterStream] using hPrefix
  have hBody := (inputs.afterInputs t.cpu.data classPointer hLive hGlobal hClass).complete
    ctx owned statOwned callOwned initOwned mmapOwned t.cpu.data caller ((base+51)+5) errorPC stop size
    bytes classPointer rep path n hPrefixNew
  rw [inputs.afterCpu,inputs.afterExternal,inputs.afterStream] at hBody
  have hCurrent : Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned t.cpu.data.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=stream.skip (n+1)) t := by
    rcases t with ⟨⟨e,nextPC⟩,w⟩
    dsimp only at hPC hw hBody
    subst nextPC w
    exact hBody
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hCurrent
  intro final hFinal
  rcases hFinal with ⟨hp,⟨map,hResult⟩,hwFinal⟩
  have frame : ∀ p, owned p → t.cpu.data.dmem.get? p=caller.dmem.get? p :=
    fun p hp => (hFrame.memory p hp).trans (hReady.frame p hp)
  exact ⟨hp,⟨classPointer,map,hResult.memory_frame frame⟩,hwFinal⟩

/-- Whole-entry safety covers every response stream, including infinite EINTR. -/
theorem ConstructorVexInputs.safe
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorVexInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (count : Nat) :
    safePrefix (worldWithCpu cpuStep external) (fun t => t.cpu.pc=stop) count
      ⟨⟨caller,base⟩,stream⟩ := by
  have hEnter := inputs.enter cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path
  apply eventually_safePrefix hEnter
  intro t ht
  rcases ht with ⟨e,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩
  let ctx := inputs.afterContext t.cpu.data classPointer hLive
  have hSafe := (inputs.afterInputs t.cpu.data classPointer hLive hGlobal hClass).safe
    ctx owned statOwned callOwned initOwned mmapOwned t.cpu.data caller ((base+51)+5) errorPC stop size
    bytes classPointer rep path count
  rw [inputs.afterCpu,inputs.afterExternal,inputs.afterStream] at hSafe
  rcases t with ⟨⟨e,nextPC⟩,w⟩
  dsimp only at hPC hw hSafe
  subst nextPC w
  exact hSafe

/-- Responsive completion has an inhabited represented final state. -/
theorem ConstructorVexInputs.witness
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorVexInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (n : Nat) (hPrefix : stream.InterruptedPrefix n)
    (hExternal : ∀ s post, external s post → ∃ t, post t) :
    ∃ final : WorldState LinuxOpenStream, final.cpu.pc=stop ∧
      (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧
      final.world=stream.skip (n+1) := by
  exact eventually_world_witness cpuStep external hExternal _ _
    (inputs.complete cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path n hPrefix)

/-- Whole-entry physical resources, checked C continuations and native-only once glue. -/
structure ConstructorLegacyInputs
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  prologue : OpenPrologueInputs cpuStep owned saveOwned prepareOwned true fsBase caller
    base initEntry onceControl stop canary
  once : ∀ e, OpenEntryReady owned true fsBase caller initEntry onceControl stop canary e →
    OnceNativeInputs cpuStep external stream owned preserved preResources available runtime e (base+51) onceEntry
      initEntry foreachEntry finalizerEntry registerEntry slot callbackReturn onceLive shimPC
  afterContext : ∀ e classPointer, onceLive e classPointer → OpenRetryContext
  afterCpu : ∀ e classPointer hLive, (afterContext e classPointer hLive).cpuStep=cpuStep
  afterExternal : ∀ e classPointer hLive, (afterContext e classPointer hLive).external=external
  afterStream : ∀ e classPointer hLive, (afterContext e classPointer hLive).stream=stream
  afterInputs : ∀ e classPointer hLive,
    Mem.loadInt e.dmem slot.toBitVec 8=some classPointer.toNat →
    ExternalClassMemory e.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64 →
    OpenInitialLegacyPhaseInputs (afterContext e classPointer hLive) owned statOwned callOwned initOwned mmapOwned
      e caller ((base+51)+5) errorPC stop size bytes classPointer rep path

/-- The complete constructor reaches the precise represented IO return for
both once outcomes, every finite EINTR prefix and all later C branches. -/
theorem ConstructorLegacyInputs.enter
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorLegacyInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
 :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ e classPointer,
        OpenEntryReady owned true fsBase caller initEntry onceControl stop canary e ∧
        OpenLoopFrame owned e t.cpu.data ∧
        Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
        ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64 ∧
        onceLive t.cpu.data classPointer ∧ t.cpu.pc=(base+51)+5 ∧ t.world=stream)
      ⟨⟨caller,base⟩,stream⟩ := by
  have hPrologue := inputs.prologue.boundary cpuStep owned saveOwned prepareOwned true fsBase caller
    base initEntry onceControl stop canary external stream
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hPrologue ?_
  intro s hs
  rcases hs with ⟨hPC,hReady,hw⟩
  have hOnce := (inputs.once s.cpu.data hReady).complete cpuStep external stream owned preserved preResources
    available runtime s.cpu.data (base+51) onceEntry initEntry foreachEntry finalizerEntry registerEntry slot
    callbackReturn onceLive shimPC
  have hStart : Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=(base+51)+5 ∧
        OnceNativeReturn owned s.cpu.data slot foreachEntry finalizerEntry onceLive t.cpu ∧ t.world=stream) s := by
    rcases s with ⟨⟨e,nextPC⟩,w⟩
    dsimp only at hPC hw hOnce
    subst nextPC w
    exact hOnce
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hStart
  intro t ht
  rcases ht with ⟨hPC,⟨classPointer,hFrame,hGlobal,hClass,hLive⟩,hw⟩
  exact ⟨s.cpu.data,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩

/-- Responsive completion retains the exact represented constructor result. -/
theorem ConstructorLegacyInputs.complete
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorLegacyInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (n : Nat) (hPrefix : stream.InterruptedPrefix n) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=stream.skip (n+1)) ⟨⟨caller,base⟩,stream⟩ := by
  have hEnter := inputs.enter cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hEnter ?_
  intro t ht
  rcases ht with ⟨e,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩
  let ctx := inputs.afterContext t.cpu.data classPointer hLive
  have hPrefixNew : ctx.stream.InterruptedPrefix n := by
    simpa only [ctx,inputs.afterStream] using hPrefix
  have hBody := (inputs.afterInputs t.cpu.data classPointer hLive hGlobal hClass).complete
    ctx owned statOwned callOwned initOwned mmapOwned t.cpu.data caller ((base+51)+5) errorPC stop size
    bytes classPointer rep path n hPrefixNew
  rw [inputs.afterCpu,inputs.afterExternal,inputs.afterStream] at hBody
  have hCurrent : Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned t.cpu.data.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=stream.skip (n+1)) t := by
    rcases t with ⟨⟨e,nextPC⟩,w⟩
    dsimp only at hPC hw hBody
    subst nextPC w
    exact hBody
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hCurrent
  intro final hFinal
  rcases hFinal with ⟨hp,⟨map,hResult⟩,hwFinal⟩
  have frame : ∀ p, owned p → t.cpu.data.dmem.get? p=caller.dmem.get? p :=
    fun p hp => (hFrame.memory p hp).trans (hReady.frame p hp)
  exact ⟨hp,⟨classPointer,map,hResult.memory_frame frame⟩,hwFinal⟩

/-- Whole-entry safety covers every response stream, including infinite EINTR. -/
theorem ConstructorLegacyInputs.safe
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorLegacyInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (count : Nat) :
    safePrefix (worldWithCpu cpuStep external) (fun t => t.cpu.pc=stop) count
      ⟨⟨caller,base⟩,stream⟩ := by
  have hEnter := inputs.enter cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path
  apply eventually_safePrefix hEnter
  intro t ht
  rcases ht with ⟨e,classPointer,hReady,hFrame,hGlobal,hClass,hLive,hPC,hw⟩
  let ctx := inputs.afterContext t.cpu.data classPointer hLive
  have hSafe := (inputs.afterInputs t.cpu.data classPointer hLive hGlobal hClass).safe
    ctx owned statOwned callOwned initOwned mmapOwned t.cpu.data caller ((base+51)+5) errorPC stop size
    bytes classPointer rep path count
  rw [inputs.afterCpu,inputs.afterExternal,inputs.afterStream] at hSafe
  rcases t with ⟨⟨e,nextPC⟩,w⟩
  dsimp only at hPC hw hSafe
  subst nextPC w
  exact hSafe

/-- Responsive completion has an inhabited represented final state. -/
theorem ConstructorLegacyInputs.witness
    (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (stream : LinuxOpenStream)
    (owned saveOwned prepareOwned preserved preResources statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop : Int64)
    (canary size : UInt64) (bytes : ByteArray)
    (onceLive : MachineData → UInt64 → Prop) (shimPC : Int64 → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : ConstructorLegacyInputs cpuStep external stream owned saveOwned prepareOwned preserved preResources
      statOwned callOwned initOwned mmapOwned available runtime fsBase caller
      base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
      canary size bytes onceLive shimPC rep path)
    (n : Nat) (hPrefix : stream.InterruptedPrefix n)
    (hExternal : ∀ s post, external s post → ∃ t, post t) :
    ∃ final : WorldState LinuxOpenStream, final.cpu.pc=stop ∧
      (∃ classPointer map, MmapPhaseResult owned caller.dmem caller classPointer map size bytes rep path final.cpu) ∧
      final.world=stream.skip (n+1) := by
  exact eventually_world_witness cpuStep external hExternal _ _
    (inputs.complete cpuStep external stream owned saveOwned prepareOwned preserved preResources
    statOwned callOwned initOwned mmapOwned available runtime fsBase caller
    base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn errorPC stop
    canary size bytes onceLive shimPC rep path n hPrefix)

end Mochi.Machine.Mmap
