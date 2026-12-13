import MochiMmap.OpenAttemptResult
import MochiMmap.OpenArgs
import MochiMmap.EffectsConj

namespace Mochi.Machine.Mmap

/-- Both argument layouts share the same descriptor continuation. -/
theorem open_result_after_arguments_target (large : Bool) (pc callPC : Int64)
    (hcall : callPC = pc+.ofNat (if large then 11 else 10)) :
    openResultTarget large (callPC+5) = pc+104 := by
  subst callPC
  cases large <;> simp only [openResultTarget,Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (Int64.ofNat 10+(5+Int64.ofNat 89) : Int64)=104 by decide,
    show (Int64.ofNat 11+(5+Int64.ofNat 88) : Int64)=104 by decide]

/-- The actual argument preparation, open CALL and result test execute in the
external response model. The standard libc contract receives the derived
flags, C-string pointer, vector count and complete saved return address. -/
theorem open_attempt_arguments_world (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (available : MachineData → LinuxOpenReply → Prop)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (large : Bool) (fsBase : BitVec 64)
    (pc callPC entry : Int64) (a b c z : UInt8) (oldCall : Int) (extra : MachineState → Prop)
    (hCallPC : callPC = pc+.ofNat (if large then 11 else 10))
    (hcodeArgs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,if large then 9 else 8] →
      BytesAt e.dmem pc.toBitVec (openArgsBytes large) →
      optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeCall : ∀ af, optionalCpuEngine cpuStep ⟨openArgsData d af,callPC⟩ =
      stepWith fetchF ⟨openArgsData d af,callPC⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,4] →
      BytesAt e.dmem (callPC+5).toBitVec (openResultBytes large) →
      optionalCpuEngine cpuStep ⟨e,(callPC+5)+.ofNat off⟩ =
        stepWith (fetchG fsBase) ⟨e,(callPC+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (openArgsBytes large))
    (hcCall : BytesAt d.dmem callPC.toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (callPC+5).toBitVec (openResultBytes large))
    (hResultOwned : ∀ i, i < 6 → owned ((callPC+5).toBitVec+BitVec.ofNat 64 i))
    (hCString : large = false → d.regs.r12.toBitVec = d.regs.rbp.toBitVec+32#64)
    (ht : entry = callPC+5+rel32Offset a b c z) (hs : callPC ≠ entry)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hentry : ∀ af, cpuStep ⟨nearCallData (openArgsData d af) (callPC+5),entry⟩ = none)
    (hexternal : ∀ af post, external ⟨⟨nearCallData (openArgsData d af) (callPC+5),entry⟩,stream⟩ post =
      libcOpenExternal runtime ⟨⟨nearCallData (openArgsData d af) (callPC+5),entry⟩,stream⟩ post)
    (hcontract : LibcOpenContract owned errnoAddress available entry runtime)
    (havailable : ∀ af, available (nearCallData (openArgsData d af) (callPC+5)) stream.current)
    (halign : (nearCallData d (callPC+5)).regs.rsp.toNat % 16 = 8)
    (hextra : ∀ af, (runtime stream.current ⟨nearCallData (openArgsData d af) (callPC+5),entry⟩).All extra) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.world = stream.advance ∧
        t.cpu.pc = (if stream.current.result.toBitVec.msb then (callPC+5)+6
          else pc+104) ∧
        ∃ argAF : Bool, ∃ returned : MachineState, ∃ resultAF : Bool,
          returned.pc = callPC+5 ∧
          LibcOpenReturn owned errnoAddress (nearCallData (openArgsData d argAF) (callPC+5)) stream.current returned ∧
          extra returned ∧ t.cpu.data = openResultData returned.data stream.current resultAF)
      ⟨⟨d,pc⟩,stream⟩ := by
  have hsArgs (off : Nat) (hoff : off ∈ [0,5,if large then 9 else 8]) : pc+.ofNat off ≠ callPC := by
    rw [hCallPC]
    cases large with
    | false =>
      have hfit : ∀ i ∈ ([0,5,8] : List Nat), i < 10 := by decide
      exact code_offset_ne pc off 10 (hfit off hoff) (by decide)
    | true =>
      have hfit : ∀ i ∈ ([0,5,9] : List Nat), i < 11 := by decide
      exact code_offset_ne pc off 11 (hfit off hoff) (by decide)
  have hargs : runsWith (optionalCpuEngine cpuStep) callPC
      (fun t => ∃ af : Bool, t.data = openArgsData d af) 3 ⟨d,pc⟩ := by
    refine open_args_loaded (optionalCpuEngine cpuStep) large fsBase d pc callPC 0 _
      hcodeArgs hcArgs hsArgs hCString ?_
    intro af
    rw [← hCallPC]
    simp only [runsWith,↓reduceIte]
    exact ⟨af,rfl⟩
  have hbefore := runsWith_optional_world cpuStep external callPC
    (fun t => ∃ af : Bool, t.data = openArgsData d af) 3 ⟨d,pc⟩ stream hargs
  refine eventually_trans (worldWithCpu cpuStep external) _ _ ⟨⟨d,pc⟩,stream⟩ hbefore ?_
  intro s hsArgsDone
  rcases s with ⟨⟨argsData,argsPC⟩,world⟩
  rcases hsArgsDone with ⟨hpc,⟨argAF,hdata⟩,hworld⟩
  dsimp only at hpc hdata hworld
  subst argsPC
  subst argsData
  subst world
  let call := nearCallData (openArgsData d argAF) (callPC+5)
  obtain ⟨word,hword,hret⟩ := nearCallData_returnPC (openArgsData d argAF) (callPC+5)
  have hfunctional := hcontract call stream.current (callPC+5) word
    (havailable argAF) halign (by rfl) (by rfl) hword hret
  have hboth := effects_all_conj (runtime stream.current ⟨call,entry⟩)
    (fun t => t.pc = callPC+5 ∧ LibcOpenReturn owned errnoAddress call stream.current t)
    extra hfunctional (hextra argAF)
  have hsummary : (runtime stream.current ⟨call,entry⟩).All
      (fun t => t.pc = callPC+5 ∧ LibcOpenReturn owned errnoAddress call stream.current t ∧ extra t) :=
    effects_all_mono _ _ _ (fun t h => ⟨h.1.1,h.1.2,h.2⟩) hboth
  have hafter := open_attempt_result_world cpuStep external owned errnoAddress runtime
    (openArgsData d argAF) stream large fsBase callPC entry a b c z oldCall extra
    (hcodeCall argAF) hcodeResult hcCall hcResult hResultOwned ht hs hslot hseparate
    (hentry argAF) (hexternal argAF) hsummary
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hafter
  intro t htResult
  rcases htResult with ⟨hworld,hpc,returned,resultAF,hretpc,hreturn,hextra,hresult⟩
  refine ⟨hworld,?_,argAF,returned,resultAF,hretpc,hreturn,hextra,hresult⟩
  simpa only [open_result_after_arguments_target large pc callPC hCallPC] using hpc

end Mochi.Machine.Mmap
