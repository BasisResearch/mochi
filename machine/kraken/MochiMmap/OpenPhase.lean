import MochiMmap.OpenTerminal
import MochiMmap.OpenSafety
import MochiMmap.FstatPrepared

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- The retry loop's exact native results supply physical constructor continuations. -/
structure OpenPhaseVexInputs
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  layout : ctx.large=false
  callerInclude : ∀ p, owned p → ctx.owned p
  initialLive : ctx.live ctx.initial
  errorTarget : errorPC=(ctx.callPC+11)+16+rel32Offset ctx.ea ctx.eb ctx.ec ctx.ez
  queryDistinct : ctx.callPC+11 ≠ errorPC
  entryDistinct : ctx.queryEntry ≠ errorPC
  decisionDistinct : ∀ off : Nat, off ∈ [0,2,5] → ((ctx.callPC+11)+5)+.ofNat off ≠ errorPC
  succeeded : ∀ (fd : UInt32), fd.toNat < 2^31 → ∀ e,
    OpenLoopFrame ctx.owned ctx.initial e → ctx.live e → e.regs.rbx=fd.toUInt64 →
    e.regs.rax.toBitVec.take 32=fd.toBitVec →
    FstatPreparedVexInputs ctx.cpuStep owned statOwned callOwned initOwned mmapOwned ctx.fsBase
      e caller (ctx.pc+104) stop size bytes fd classPointer rep path
  failed : ∀ (number : UInt32), 0 < number.toNat → number.toNat < 2^31 → number ≠ 4 → ∀ e,
    OpenLoopFrame ctx.owned ctx.initial e → ctx.live e → e.regs.rdi.toUInt32=number →
    OpenErrorIOInputs (optionalCpuEngine ctx.cpuStep) owned false ctx.fsBase e caller errorPC stop rep number path

/-- Any finite EINTR prefix executes every constructor branch through represented return. -/
theorem OpenPhaseVexInputs.finish
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseVexInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (s : WorldState LinuxOpenStream) (hResult : ctx.Result n s)
    (hTerminal : (ctx.stream.skip n).current ≠ .interrupted) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned ctx.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) s := by
  rcases hResult with ⟨hw,hpc,hFrame,hLive,hBX,hAX,hErrno⟩
  have callerFrame : ∀ p, owned p → s.cpu.data.dmem.get? p=ctx.initial.dmem.get? p :=
    fun p hp => hFrame.memory p (inputs.callerInclude p hp)
  cases hReply : (ctx.stream.skip n).current with
  | interrupted => exact False.elim (hTerminal hReply)
  | descriptor fd signed =>
    have hp : s.cpu.pc=ctx.pc+104 := by
      simpa only [hReply,LinuxOpenReply.result_sign,Bool.false_eq_true,ite_false] using hpc
    have hb : s.cpu.data.regs.rbx=fd.toUInt64 := by simpa only [hReply,LinuxOpenReply.result] using hBX
    have ha : s.cpu.data.regs.rax.toBitVec.take 32=fd.toBitVec := by
      simpa only [hReply,LinuxOpenReply.result] using hAX
    have hTail := (inputs.succeeded fd signed s.cpu.data hFrame hLive hb ha).complete
      ctx.cpuStep owned statOwned callOwned initOwned mmapOwned ctx.fsBase s.cpu.data caller
      (ctx.pc+104) stop size bytes fd classPointer rep path ctx.external s.world
    have hStart : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun final => final.cpu.pc=stop ∧
          (∃ map, MmapPhaseResult owned s.cpu.data.dmem caller classPointer map size bytes rep path final.cpu) ∧
          final.world=s.world) s := by
      rcases s with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hp hTail
      subst nextPC
      exact hTail
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ hStart
    intro final hFinal
    rcases hFinal with ⟨hp,⟨map,hResult⟩,hwFinal⟩
    exact ⟨hp,⟨map,hResult.memory_frame callerFrame⟩,hwFinal.trans hw⟩
  | error number positive signed terminal =>
    have hp : s.cpu.pc=ctx.callPC+11 := by
      simpa only [hReply,LinuxOpenReply.result_sign,ite_true,Int64.add_assoc,
        show (5+6 : Int64)=11 by decide] using hpc
    have he : Mem.loadInt s.cpu.data.dmem ctx.errnoAddress.toBitVec 4=some (number.toNat : Int) := by
      simpa [hReply,LinuxOpenReply.errorNumber] using hErrno
    have hLookup := ctx.terminal_errno s.cpu.data number errorPC hFrame hLive terminal he inputs.errorTarget
      inputs.queryDistinct inputs.entryDistinct inputs.decisionDistinct
    have hLooked := runsWith_optional_world ctx.cpuStep ctx.external errorPC _ 5
      ⟨s.cpu.data,ctx.callPC+11⟩ s.world hLookup
    have hStart : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun t => t.cpu.pc=errorPC ∧
          (OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧ ctx.live t.cpu.data ∧
            t.cpu.data.regs.rbx=s.cpu.data.regs.rbx ∧ t.cpu.data.regs.rdi.toUInt32=number) ∧
          t.world=s.world) s := by
      rcases s with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hp hLooked
      subst nextPC
      exact hLooked
    refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hStart ?_
    intro t ht
    rcases ht with ⟨hPC,⟨hF,hL,_,hNumber⟩,hWorld⟩
    have hTail := (inputs.failed number positive signed terminal t.cpu.data hF hL hNumber).complete
      (optionalCpuEngine ctx.cpuStep) owned false ctx.fsBase t.cpu.data caller errorPC stop rep number path
    have hReturned := runsWith_optional_world ctx.cpuStep ctx.external stop _ 24
      ⟨t.cpu.data,errorPC⟩ t.world hTail
    have hCurrent : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun final => final.cpu.pc=stop ∧
          (∃ value, IOObjectReturn owned t.cpu.data.dmem caller true value final.cpu ∧
            rep final.cpu.data.dmem value number path) ∧ final.world=t.world) t := by
      rcases t with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hPC hReturned
      subst nextPC
      exact hReturned
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ hCurrent
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hwFinal⟩
    have frame : ∀ p, owned p → t.cpu.data.dmem.get? p=ctx.initial.dmem.get? p :=
      fun p hp => hF.memory p (inputs.callerInclude p hp)
    exact ⟨hp,⟨0,Or.inr ⟨value,number,positive,signed,hIO.memory_frame frame,hRep⟩⟩,
      hwFinal.trans (hWorld.trans hw)⟩

/-- A responsive open stream executes every branch through represented return. -/
theorem OpenPhaseVexInputs.complete
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseVexInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (hPrefix : ctx.stream.InterruptedPrefix n) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned ctx.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  have hOpen := ctx.complete n inputs.initialLive hPrefix
  refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hOpen ?_
  intro s hs
  exact inputs.finish ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n s hs.1 hs.2

/-- Every finite prefix is safe for every reply stream, including infinite EINTR. -/
theorem OpenPhaseVexInputs.safe
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseVexInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path) (count : Nat) :
    safePrefix (worldWithCpu ctx.cpuStep ctx.external) (fun t => t.cpu.pc=stop) count
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  apply safePrefix_bind (worldWithCpu ctx.cpuStep ctx.external) ctx.Finished (fun t => t.cpu.pc=stop)
    count _ (ctx.initial_safe inputs.initialLive count)
  intro s hs
  rcases hs with ⟨n,hResult,hTerminal⟩
  have hFinish := inputs.finish ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n s hResult hTerminal
  exact eventually_safePrefix hFinish
    (fun t ht => safePrefix_finish (worldWithCpu ctx.cpuStep ctx.external) (fun u => u.cpu.pc=stop) count t ht.1)

/-- The retry loop's exact native results supply physical constructor continuations. -/
structure OpenPhaseLegacyInputs
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  layout : ctx.large=true
  callerInclude : ∀ p, owned p → ctx.owned p
  initialLive : ctx.live ctx.initial
  errorTarget : errorPC=(ctx.callPC+11)+16+rel32Offset ctx.ea ctx.eb ctx.ec ctx.ez
  queryDistinct : ctx.callPC+11 ≠ errorPC
  entryDistinct : ctx.queryEntry ≠ errorPC
  decisionDistinct : ∀ off : Nat, off ∈ [0,2,5] → ((ctx.callPC+11)+5)+.ofNat off ≠ errorPC
  succeeded : ∀ (fd : UInt32), fd.toNat < 2^31 → ∀ e,
    OpenLoopFrame ctx.owned ctx.initial e → ctx.live e → e.regs.rbx=fd.toUInt64 →
    e.regs.rax.toBitVec.take 32=fd.toBitVec →
    FstatPreparedLegacyInputs ctx.cpuStep owned statOwned callOwned initOwned mmapOwned ctx.fsBase
      e caller (ctx.pc+104) stop size bytes fd classPointer rep path
  failed : ∀ (number : UInt32), 0 < number.toNat → number.toNat < 2^31 → number ≠ 4 → ∀ e,
    OpenLoopFrame ctx.owned ctx.initial e → ctx.live e → e.regs.rdi.toUInt32=number →
    OpenErrorIOInputs (optionalCpuEngine ctx.cpuStep) owned true ctx.fsBase e caller errorPC stop rep number path

/-- Any finite EINTR prefix executes every constructor branch through represented return. -/
theorem OpenPhaseLegacyInputs.finish
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseLegacyInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (s : WorldState LinuxOpenStream) (hResult : ctx.Result n s)
    (hTerminal : (ctx.stream.skip n).current ≠ .interrupted) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned ctx.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) s := by
  rcases hResult with ⟨hw,hpc,hFrame,hLive,hBX,hAX,hErrno⟩
  have callerFrame : ∀ p, owned p → s.cpu.data.dmem.get? p=ctx.initial.dmem.get? p :=
    fun p hp => hFrame.memory p (inputs.callerInclude p hp)
  cases hReply : (ctx.stream.skip n).current with
  | interrupted => exact False.elim (hTerminal hReply)
  | descriptor fd signed =>
    have hp : s.cpu.pc=ctx.pc+104 := by
      simpa only [hReply,LinuxOpenReply.result_sign,Bool.false_eq_true,ite_false] using hpc
    have hb : s.cpu.data.regs.rbx=fd.toUInt64 := by simpa only [hReply,LinuxOpenReply.result] using hBX
    have ha : s.cpu.data.regs.rax.toBitVec.take 32=fd.toBitVec := by
      simpa only [hReply,LinuxOpenReply.result] using hAX
    have hTail := (inputs.succeeded fd signed s.cpu.data hFrame hLive hb ha).complete
      ctx.cpuStep owned statOwned callOwned initOwned mmapOwned ctx.fsBase s.cpu.data caller
      (ctx.pc+104) stop size bytes fd classPointer rep path ctx.external s.world
    have hStart : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun final => final.cpu.pc=stop ∧
          (∃ map, MmapPhaseResult owned s.cpu.data.dmem caller classPointer map size bytes rep path final.cpu) ∧
          final.world=s.world) s := by
      rcases s with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hp hTail
      subst nextPC
      exact hTail
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ hStart
    intro final hFinal
    rcases hFinal with ⟨hp,⟨map,hResult⟩,hwFinal⟩
    exact ⟨hp,⟨map,hResult.memory_frame callerFrame⟩,hwFinal.trans hw⟩
  | error number positive signed terminal =>
    have hp : s.cpu.pc=ctx.callPC+11 := by
      simpa only [hReply,LinuxOpenReply.result_sign,ite_true,Int64.add_assoc,
        show (5+6 : Int64)=11 by decide] using hpc
    have he : Mem.loadInt s.cpu.data.dmem ctx.errnoAddress.toBitVec 4=some (number.toNat : Int) := by
      simpa [hReply,LinuxOpenReply.errorNumber] using hErrno
    have hLookup := ctx.terminal_errno s.cpu.data number errorPC hFrame hLive terminal he inputs.errorTarget
      inputs.queryDistinct inputs.entryDistinct inputs.decisionDistinct
    have hLooked := runsWith_optional_world ctx.cpuStep ctx.external errorPC _ 5
      ⟨s.cpu.data,ctx.callPC+11⟩ s.world hLookup
    have hStart : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun t => t.cpu.pc=errorPC ∧
          (OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧ ctx.live t.cpu.data ∧
            t.cpu.data.regs.rbx=s.cpu.data.regs.rbx ∧ t.cpu.data.regs.rdi.toUInt32=number) ∧
          t.world=s.world) s := by
      rcases s with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hp hLooked
      subst nextPC
      exact hLooked
    refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hStart ?_
    intro t ht
    rcases ht with ⟨hPC,⟨hF,hL,_,hNumber⟩,hWorld⟩
    have hTail := (inputs.failed number positive signed terminal t.cpu.data hF hL hNumber).complete
      (optionalCpuEngine ctx.cpuStep) owned true ctx.fsBase t.cpu.data caller errorPC stop rep number path
    have hReturned := runsWith_optional_world ctx.cpuStep ctx.external stop _ 24
      ⟨t.cpu.data,errorPC⟩ t.world hTail
    have hCurrent : Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun final => final.cpu.pc=stop ∧
          (∃ value, IOObjectReturn owned t.cpu.data.dmem caller true value final.cpu ∧
            rep final.cpu.data.dmem value number path) ∧ final.world=t.world) t := by
      rcases t with ⟨⟨e,nextPC⟩,w⟩
      dsimp only at hPC hReturned
      subst nextPC
      exact hReturned
    apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ hCurrent
    intro final hFinal
    rcases hFinal with ⟨hp,⟨value,hIO,hRep⟩,hwFinal⟩
    have frame : ∀ p, owned p → t.cpu.data.dmem.get? p=ctx.initial.dmem.get? p :=
      fun p hp => hF.memory p (inputs.callerInclude p hp)
    exact ⟨hp,⟨0,Or.inr ⟨value,number,positive,signed,hIO.memory_frame frame,hRep⟩⟩,
      hwFinal.trans (hWorld.trans hw)⟩

/-- A responsive open stream executes every branch through represented return. -/
theorem OpenPhaseLegacyInputs.complete
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseLegacyInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path)
    (n : Nat) (hPrefix : ctx.stream.InterruptedPrefix n) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun final => final.cpu.pc=stop ∧
        (∃ map, MmapPhaseResult owned ctx.initial.dmem caller classPointer map size bytes rep path final.cpu) ∧
        final.world=ctx.stream.skip (n+1)) ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  have hOpen := ctx.complete n inputs.initialLive hPrefix
  refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hOpen ?_
  intro s hs
  exact inputs.finish ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n s hs.1 hs.2

/-- Every finite prefix is safe for every reply stream, including infinite EINTR. -/
theorem OpenPhaseLegacyInputs.safe
    (ctx : OpenRetryContext) (owned statOwned callOwned initOwned mmapOwned : BitVec 64 → Prop)
    (caller : MachineData) (errorPC stop : Int64) (size : UInt64) (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : OpenPhaseLegacyInputs ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
      bytes classPointer rep path) (count : Nat) :
    safePrefix (worldWithCpu ctx.cpuStep ctx.external) (fun t => t.cpu.pc=stop) count
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  apply safePrefix_bind (worldWithCpu ctx.cpuStep ctx.external) ctx.Finished (fun t => t.cpu.pc=stop)
    count _ (ctx.initial_safe inputs.initialLive count)
  intro s hs
  rcases hs with ⟨n,hResult,hTerminal⟩
  have hFinish := inputs.finish ctx owned statOwned callOwned initOwned mmapOwned caller errorPC stop size
    bytes classPointer rep path n s hResult hTerminal
  exact eventually_safePrefix hFinish
    (fun t ht => safePrefix_finish (worldWithCpu ctx.cpuStep ctx.external) (fun u => u.cpu.pc=stop) count t ht.1)

end Mochi.Machine.Mmap
