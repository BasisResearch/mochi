import MochiMmap.OpenLoopBytes
import MochiMmap.OpenInterruptedAttempt

namespace Mochi.Machine.Mmap

/-- Concrete code and retained resources for all attempts of one constructor.
Only standard runtime effects and availability are supplied by this context. -/
structure OpenRetryContext where
  cpuStep : MachineState → Option Effects
  external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop
  owned : BitVec 64 → Prop
  queryOwned : BitVec 64 → Prop
  errnoAddress : UInt64
  available : MachineData → LinuxOpenReply → Prop
  runtime : LinuxOpenReply → MachineState → Effects
  queryRuntime : MachineState → Effects
  live : MachineData → Prop
  large : Bool
  fsBase : BitVec 64
  initial : MachineData
  stream : LinuxOpenStream
  pc : Int64
  callPC : Int64
  entry : Int64
  queryEntry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  qa : UInt8
  qb : UInt8
  qc : UInt8
  qz : UInt8
  ea : UInt8
  eb : UInt8
  ec : UInt8
  ez : UInt8
  callPC_eq : callPC=pc+.ofNat (if large then 11 else 10)
  code : BytesAt initial.dmem pc.toBitVec
    (openLoopBytes large a b c z qa qb qc qz ea eb ec ez)
  codeOwned : ∀ i, i < (if large then 44 else 43) → owned (pc.toBitVec+BitVec.ofNat 64 i)
  cString : large=false → initial.regs.r12.toBitVec=initial.regs.rbp.toBitVec+32#64
  callTarget : entry=callPC+5+rel32Offset a b c z
  callDistinct : callPC ≠ entry
  callSeparate : ∀ p, owned p → ∀ i, i < 8 →
    p ≠ initial.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  callAlign : (nearCallData initial (callPC+5)).regs.rsp.toNat % 16=8
  queryInclude : ∀ p, owned p → queryOwned p
  pathTagOwned : owned (initial.regs.rbp.toBitVec+7#64)
  pathTag : Mem.loadInt initial.dmem (initial.regs.rbp.toBitVec+7#64) 1=some 249
  errnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i)
  querySeparate : ∀ p, queryOwned p → ∀ i, i < 8 →
    p ≠ initial.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  queryTarget : queryEntry=(callPC+11)+5+rel32Offset qa qb qc qz
  queryDistinct : queryEntry ≠ pc
  argsCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,if large then 9 else 8] →
    BytesAt e.dmem pc.toBitVec (openArgsBytes large) →
    optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  callCode : ∀ e : MachineData, BytesAt e.dmem callPC.toBitVec [0xe8,a,b,c,z] →
    optionalCpuEngine cpuStep ⟨e,callPC⟩=stepWith fetchF ⟨e,callPC⟩
  resultCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,4] →
    BytesAt e.dmem (callPC+5).toBitVec (openResultBytes large) →
    optionalCpuEngine cpuStep ⟨e,(callPC+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(callPC+5)+.ofNat off⟩
  queryCode : ∀ e : MachineData, BytesAt e.dmem (callPC+11).toBitVec [0xe8,qa,qb,qc,qz] →
    optionalCpuEngine cpuStep ⟨e,callPC+11⟩=stepWith fetchF ⟨e,callPC+11⟩
  queryRuntimeCode : ∀ e : MachineData,
    optionalCpuEngine cpuStep ⟨e,queryEntry⟩=queryRuntime ⟨e,queryEntry⟩
  decisionCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,5] →
    BytesAt e.dmem ((callPC+11)+5).toBitVec (openErrnoBytes ea eb ec ez) →
    optionalCpuEngine cpuStep ⟨e,((callPC+11)+5)+.ofNat off⟩=
      stepWith (fetchG fsBase) ⟨e,((callPC+11)+5)+.ofNat off⟩
  tagCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
    BytesAt e.dmem ((callPC+11)+16).toBitVec (openTagBytes large) →
    optionalCpuEngine cpuStep ⟨e,((callPC+11)+16)+.ofNat off⟩=
      stepWith (fetchG fsBase) ⟨e,((callPC+11)+16)+.ofNat off⟩
  entryAbsent : ∀ e : MachineData, cpuStep ⟨e,entry⟩=none
  externalOpen : ∀ e : MachineData, ∀ s post,
    external ⟨⟨e,entry⟩,s⟩ post=libcOpenExternal runtime ⟨⟨e,entry⟩,s⟩ post
  contract : LibcOpenContract owned errnoAddress available entry runtime
  queryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime
  availableAt : ∀ k e af, OpenLoopFrame owned initial e → live e →
    available (nearCallData (openArgsData e af) (callPC+5)) (stream.skip k).current
  liveAt : ∀ k e af, OpenLoopFrame owned initial e → live e →
    (runtime (stream.skip k).current ⟨nearCallData (openArgsData e af) (callPC+5),entry⟩).All
      (fun t => live t.data)
  liveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
    after.regs.rsp=before.regs.rsp → live before → live after
  liveSlot : ∀ e, OpenLoopFrame owned initial e → live e →
    ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  liveCall : ∀ e returnPC, live e → live (nearCallData e returnPC)

namespace OpenRetryContext

/-- The chosen code remains loaded at every retry boundary. -/
theorem loaded (ctx : OpenRetryContext) (e : MachineData)
    (hframe : OpenLoopFrame ctx.owned ctx.initial e) :
    BytesAt e.dmem ctx.pc.toBitVec
      (openLoopBytes ctx.large ctx.a ctx.b ctx.c ctx.z ctx.qa ctx.qb ctx.qc ctx.qz
        ctx.ea ctx.eb ctx.ec ctx.ez) :=
  hframe.code ctx.owned ctx.large ctx.a ctx.b ctx.c ctx.z ctx.qa ctx.qb ctx.qc ctx.qz
    ctx.ea ctx.eb ctx.ec ctx.ez ctx.initial e ctx.pc ctx.code ctx.codeOwned

/-- An attempt's complete postcondition references the original caller and
exactly one new reply, even after preceding EINTR iterations. -/
def Result (ctx : OpenRetryContext) (k : Nat) (t : WorldState LinuxOpenStream) : Prop :=
  t.world=ctx.stream.skip (k+1) ∧
  t.cpu.pc=(if (ctx.stream.skip k).current.result.toBitVec.msb then (ctx.callPC+5)+6 else ctx.pc+104) ∧
  OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧ ctx.live t.cpu.data ∧
  t.cpu.data.regs.rbx=(ctx.stream.skip k).current.result.toUInt64 ∧
  t.cpu.data.regs.rax.toBitVec.take 32=(ctx.stream.skip k).current.result.toBitVec ∧
  match (ctx.stream.skip k).current.errorNumber with
    | none => True
    | some number => Mem.loadInt t.cpu.data.dmem ctx.errnoAddress.toBitVec 4=some number.toNat

/-- The original invariant supplies every actual argument/CALL/result step. -/
theorem attempt (ctx : OpenRetryContext) (e : MachineData) (k : Nat)
    (hframe : OpenLoopFrame ctx.owned ctx.initial e) (hlive : ctx.live e) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external) (ctx.Result k)
      ⟨⟨e,ctx.pc⟩,ctx.stream.skip k⟩ := by
  obtain ⟨hcArgs,hcCall,hcResult,_,_,_⟩ := open_loop_bytes_fields ctx.large
    ctx.a ctx.b ctx.c ctx.z ctx.qa ctx.qb ctx.qc ctx.qz ctx.ea ctx.eb ctx.ec ctx.ez
    ctx.pc ctx.callPC ctx.callPC_eq (ctx.loaded e hframe)
  obtain ⟨hResultOwned,_,_,_⟩ := open_loop_owned_fields ctx.owned ctx.large ctx.pc ctx.callPC
    ctx.callPC_eq ctx.codeOwned
  obtain ⟨oldCall,hslot⟩ := ctx.liveSlot e hframe hlive
  have hCString : ctx.large=false → e.regs.r12.toBitVec=e.regs.rbp.toBitVec+32#64 := by
    simpa only [hframe.r12,hframe.path] using ctx.cString
  have hSeparate : ∀ p, ctx.owned p → ∀ i, i < 8 →
      p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    simpa only [hframe.stack] using ctx.callSeparate
  have hAlign : (nearCallData e (ctx.callPC+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,hframe.stack] using ctx.callAlign
  have h := open_attempt_frame_world ctx.cpuStep ctx.external ctx.owned ctx.errnoAddress
    ctx.available ctx.runtime e (ctx.stream.skip k) ctx.large ctx.fsBase ctx.pc ctx.callPC ctx.entry
    ctx.a ctx.b ctx.c ctx.z oldCall ctx.live ctx.callPC_eq ctx.argsCode
    (fun af => ctx.callCode (openArgsData e af) hcCall) ctx.resultCode
    hcArgs hcCall hcResult hResultOwned hCString ctx.callTarget ctx.callDistinct hslot hSeparate
    (fun _ => ctx.entryAbsent _) (fun _ post => ctx.externalOpen _ _ post) ctx.contract
    (fun af => ctx.availableAt k e af hframe hlive) hAlign
    (fun af => ctx.liveAt k e af hframe hlive) ctx.liveFrame
  apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ h
  intro t ht
  rcases ht with ⟨hworld,hpc,hreturned,hlive,hbx,hax,herrno⟩
  exact ⟨hworld,hpc,hframe.trans hreturned,hlive,hbx,hax,herrno⟩

/-- A complete fetched EINTR iteration restores the invariant for the next
reply, including its code, saved path, errno access and caller resources. -/
theorem interrupted (ctx : OpenRetryContext) (e : MachineData) (k : Nat)
    (hframe : OpenLoopFrame ctx.owned ctx.initial e) (hlive : ctx.live e)
    (hInterrupted : (ctx.stream.skip k).current=.interrupted) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun t => t.cpu.pc=ctx.pc ∧ OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧
        ctx.live t.cpu.data ∧ t.world=ctx.stream.skip (k+1)) ⟨⟨e,ctx.pc⟩,ctx.stream.skip k⟩ := by
  obtain ⟨hcArgs,hcCall,hcResult,hcQuery,hcDecision,hcTag⟩ := open_loop_bytes_fields ctx.large
    ctx.a ctx.b ctx.c ctx.z ctx.qa ctx.qb ctx.qc ctx.qz ctx.ea ctx.eb ctx.ec ctx.ez
    ctx.pc ctx.callPC ctx.callPC_eq (ctx.loaded e hframe)
  obtain ⟨hResultOwned,hQueryOwned,hDecisionOwned,hTagOwned⟩ := open_loop_owned_fields ctx.owned
    ctx.large ctx.pc ctx.callPC ctx.callPC_eq ctx.codeOwned
  obtain ⟨oldCall,hslot⟩ := ctx.liveSlot e hframe hlive
  have hCString : ctx.large=false → e.regs.r12.toBitVec=e.regs.rbp.toBitVec+32#64 := by
    simpa only [hframe.r12,hframe.path] using ctx.cString
  have hSeparate : ∀ p, ctx.owned p → ∀ i, i < 8 →
      p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    simpa only [hframe.stack] using ctx.callSeparate
  have hQuerySeparate : ∀ p, ctx.queryOwned p → ∀ i, i < 8 →
      p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    simpa only [hframe.stack] using ctx.querySeparate
  have hAlign : (nearCallData e (ctx.callPC+5)).regs.rsp.toNat % 16=8 := by
    simpa only [nearCallData,eqCallData,hframe.stack] using ctx.callAlign
  have hPathTagOwned : ctx.owned (e.regs.rbp.toBitVec+7#64) := by
    simpa only [hframe.path] using ctx.pathTagOwned
  have hTag : Mem.loadInt e.dmem (e.regs.rbp.toBitVec+7#64) 1=some 249 := by
    rw [hframe.path]
    apply Eq.trans (loadInt_frame _ 1 hframe.memory ?_) ctx.pathTag
    intro i hi
    have hi0 : i=0 := by omega
    simpa only [hi0,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using ctx.pathTagOwned
  have h := open_interrupted_attempt_world ctx.cpuStep ctx.external ctx.owned ctx.errnoAddress
    ctx.available ctx.runtime e (ctx.stream.skip k) ctx.large ctx.fsBase ctx.pc ctx.callPC ctx.entry
    ctx.a ctx.b ctx.c ctx.z oldCall ctx.live ctx.callPC_eq ctx.argsCode
    (fun af => ctx.callCode (openArgsData e af) hcCall) ctx.resultCode
    hcArgs hcCall hcResult hResultOwned hCString ctx.callTarget ctx.callDistinct hslot hSeparate
    (fun _ => ctx.entryAbsent _) (fun _ post => ctx.externalOpen _ _ post) ctx.contract
    (fun af => ctx.availableAt k e af hframe hlive) hAlign
    (fun af => ctx.liveAt k e af hframe hlive) ctx.liveFrame
    ctx.queryOwned ctx.queryEntry ctx.queryRuntime ctx.qa ctx.qb ctx.qc ctx.qz ctx.ea ctx.eb ctx.ec ctx.ez
    hInterrupted ctx.queryInclude hcQuery hcDecision hcTag hQueryOwned hDecisionOwned hTagOwned
    hPathTagOwned hTag ctx.errnoOwned hQuerySeparate ctx.queryCode ctx.queryRuntimeCode ctx.decisionCode
    ctx.tagCode ctx.queryTarget ctx.queryDistinct ctx.queryContract
    (fun r hfr hli => ctx.liveSlot r (hframe.trans hfr) hli) ctx.liveCall
  apply eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _ ?_ h
  intro t ht
  rcases ht with ⟨hpc,hreturned,hlive,hworld⟩
  exact ⟨hpc,hframe.trans hreturned,hlive,hworld⟩

/-- Every finite EINTR prefix completes its concrete machine loop and final
open attempt while retaining the original caller resources. -/
theorem finite_prefix (ctx : OpenRetryContext) (n : Nat) :
    ∀ k e, OpenLoopFrame ctx.owned ctx.initial e → ctx.live e →
      (ctx.stream.skip k).InterruptedPrefix n →
      Eventually (worldWithCpu ctx.cpuStep ctx.external) (ctx.Result (k+n))
        ⟨⟨e,ctx.pc⟩,ctx.stream.skip k⟩ := by
  induction n with
  | zero =>
    intro k e hframe hlive _
    exact ctx.attempt e k hframe hlive
  | succ n ih =>
    intro k e hframe hlive hp
    obtain ⟨hi,hp⟩ := (LinuxOpenStream.prefix_succ (ctx.stream.skip k) n).mp hp
    have hpNext : (ctx.stream.skip (k+1)).InterruptedPrefix n := by
      simpa only [LinuxOpenStream.skip_succ] using hp
    have hstep := ctx.interrupted e k hframe hlive hi
    refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hstep ?_
    intro t ht
    rcases t with ⟨⟨r,nextPC⟩,s⟩
    rcases ht with ⟨hpc,hfr,hli,hworld⟩
    dsimp only at hpc hfr hli hworld
    subst nextPC
    subst s
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (k+1) r hfr hli hpNext

/-- A responsive stream reaches its first terminal open reply through the
concrete machine loop, with the exact response index and original frame. -/
theorem complete (ctx : OpenRetryContext) (n : Nat) (hlive : ctx.live ctx.initial)
    (hprefix : ctx.stream.InterruptedPrefix n) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun t => ctx.Result n t ∧ (ctx.stream.skip n).current ≠ .interrupted)
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  have h := ctx.finite_prefix n 0 ctx.initial (OpenLoopFrame.refl ctx.owned ctx.initial) hlive
    (by simpa only [LinuxOpenStream.skip_zero] using hprefix)
  have hstart : Eventually (worldWithCpu ctx.cpuStep ctx.external) (ctx.Result n)
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
    simpa only [Nat.zero_add,LinuxOpenStream.skip_zero] using h
  exact eventually_weaken (worldWithCpu ctx.cpuStep ctx.external) _ _ _
    (fun _ ht => ⟨ht,hprefix.2⟩) hstart

/-- Every finite prefix consisting entirely of interruptions executes safely
back to its next argument boundary, including an infinite EINTR stream. -/
theorem interrupted_prefix (ctx : OpenRetryContext) (n : Nat) :
    ∀ k e, OpenLoopFrame ctx.owned ctx.initial e → ctx.live e →
      (∀ i, i < n → (ctx.stream.skip (k+i)).current=.interrupted) →
      Eventually (worldWithCpu ctx.cpuStep ctx.external)
        (fun t => t.cpu.pc=ctx.pc ∧ OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧
          ctx.live t.cpu.data ∧ t.world=ctx.stream.skip (k+n))
        ⟨⟨e,ctx.pc⟩,ctx.stream.skip k⟩ := by
  induction n with
  | zero =>
    intro k e hframe hlive _
    exact .done _ ⟨rfl,hframe,hlive,rfl⟩
  | succ n ih =>
    intro k e hframe hlive hp
    have hi : (ctx.stream.skip k).current=.interrupted := by
      simpa only [Nat.add_zero] using hp 0 (by omega)
    have hpNext : ∀ i, i < n → (ctx.stream.skip ((k+1)+i)).current=.interrupted := by
      intro i hi
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using hp (i+1) (by omega)
    have hstep := ctx.interrupted e k hframe hlive hi
    refine eventually_trans (worldWithCpu ctx.cpuStep ctx.external) _ _ _ hstep ?_
    intro t ht
    rcases t with ⟨⟨r,nextPC⟩,s⟩
    rcases ht with ⟨hpc,hfr,hli,hworld⟩
    dsimp only at hpc hfr hli hworld
    subst nextPC
    subst s
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (k+1) r hfr hli hpNext

/-- Completion needs a terminal reply, while each finite prefix of permanent
interruption retains a loaded next attempt and the original caller frame. -/
theorem permanent_interruption (ctx : OpenRetryContext) (n : Nat)
    (hlive : ctx.live ctx.initial)
    (hall : ∀ i, (ctx.stream.skip i).current=.interrupted) :
    Eventually (worldWithCpu ctx.cpuStep ctx.external)
      (fun t => t.cpu.pc=ctx.pc ∧ OpenLoopFrame ctx.owned ctx.initial t.cpu.data ∧
        ctx.live t.cpu.data ∧ t.world=ctx.stream.skip n)
      ⟨⟨ctx.initial,ctx.pc⟩,ctx.stream⟩ := by
  have h := ctx.interrupted_prefix n 0 ctx.initial (OpenLoopFrame.refl ctx.owned ctx.initial) hlive
    (fun i _ => by simpa only [Nat.zero_add] using hall i)
  simpa only [Nat.zero_add,LinuxOpenStream.skip_zero] using h

end OpenRetryContext

end Mochi.Machine.Mmap
