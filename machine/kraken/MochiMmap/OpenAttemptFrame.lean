import MochiMmap.OpenLoopFrame

namespace Mochi.Machine.Mmap

/-- The complete attempted open establishes the concrete continuation,
descriptor bits, errno word and live selected resources for the loop body. -/
theorem open_attempt_frame_world (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (available : MachineData → LinuxOpenReply → Prop)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (large : Bool) (fsBase : BitVec 64)
    (pc callPC entry : Int64) (a b c z : UInt8) (oldCall : Int) (live : MachineData → Prop)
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
    (hextra : ∀ af, (runtime stream.current ⟨nearCallData (openArgsData d af) (callPC+5),entry⟩).All (fun t => live t.data))
    (hLiveFrame : ∀ before after : MachineData, after.dmem = before.dmem →
      after.regs.rsp = before.regs.rsp → live before → live after) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.world = stream.advance ∧
        t.cpu.pc = (if stream.current.result.toBitVec.msb then (callPC+5)+6 else pc+104) ∧
        OpenLoopFrame owned d t.cpu.data ∧ live t.cpu.data ∧
        t.cpu.data.regs.rbx = stream.current.result.toUInt64 ∧
        t.cpu.data.regs.rax.toBitVec.take 32 = stream.current.result.toBitVec ∧
        match stream.current.errorNumber with
          | none => True
          | some number => Mem.loadInt t.cpu.data.dmem errnoAddress.toBitVec 4 = some number.toNat)
      ⟨⟨d,pc⟩,stream⟩ := by
  have h := open_attempt_arguments_world cpuStep external owned errnoAddress available runtime
    d stream large fsBase pc callPC entry a b c z oldCall (fun t => live t.data)
    hCallPC hcodeArgs hcodeCall hcodeResult hcArgs hcCall hcResult hResultOwned hCString ht hs
    hslot hseparate hentry hexternal hcontract havailable halign hextra
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ h
  intro t htResult
  rcases htResult with ⟨hworld,hpc,argAF,returned,resultAF,hretpc,hreturn,hlive,hresult⟩
  rcases returned with ⟨r,returnPC⟩
  change returnPC = callPC+5 at hretpc
  subst returnPC
  refine ⟨hworld,hpc,?_,?_,?_,?_,?_⟩
  · rw [hresult]
    exact open_attempt_result_frame owned errnoAddress d r stream.current argAF resultAF
      (callPC+5) hreturn hseparate
  · rw [hresult]
    exact hLiveFrame r (openResultData r stream.current resultAF) rfl rfl hlive
  · rw [hresult]
    rfl
  · rw [hresult]
    exact hreturn.value
  · rw [hresult]
    exact hreturn.errno

end Mochi.Machine.Mmap
