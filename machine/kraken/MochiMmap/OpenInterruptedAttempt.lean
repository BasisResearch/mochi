import MochiMmap.OpenAttemptFrame
import MochiMmap.OpenErrnoRetry
import MochiMmap.OpenRetryLayout

namespace Mochi.Machine.Mmap

/-- One complete EINTR iteration executes the fetched C blocks and supplied
standard library actions, returns to argument preparation and advances the
response stream once with the selected caller and live resources retained. -/
theorem open_interrupted_attempt_world (cpuStep : MachineState → Option Effects)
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
      after.regs.rsp = before.regs.rsp → live before → live after)
    (queryOwned : BitVec 64 → Prop) (queryEntry : Int64) (queryRuntime : MachineState → Effects)
    (qa qb qc qz ea eb ec ez : UInt8)
    (hInterrupted : stream.current = .interrupted)
    (hInclude : ∀ p, owned p → queryOwned p)
    (hcQuery : BytesAt d.dmem (callPC+11).toBitVec [0xe8,qa,qb,qc,qz])
    (hcDecision : BytesAt d.dmem ((callPC+11)+5).toBitVec (openErrnoBytes ea eb ec ez))
    (hcTag : BytesAt d.dmem ((callPC+11)+16).toBitVec (openTagBytes large))
    (hQueryOwned : ∀ i, i < 5 → owned ((callPC+11).toBitVec+BitVec.ofNat 64 i))
    (hDecisionOwned : ∀ i, i < 11 → owned (((callPC+11)+5).toBitVec+BitVec.ofNat 64 i))
    (hTagOwned : ∀ i, i < 6 → owned (((callPC+11)+16).toBitVec+BitVec.ofNat 64 i))
    (hPathTagOwned : owned (d.regs.rbp.toBitVec+7#64))
    (hPathTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1 = some 249)
    (hErrnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i))
    (hQuerySeparate : ∀ p, queryOwned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hcodeQuery : ∀ e : MachineData, BytesAt e.dmem (callPC+11).toBitVec [0xe8,qa,qb,qc,qz] →
      optionalCpuEngine cpuStep ⟨e,callPC+11⟩ = stepWith fetchF ⟨e,callPC+11⟩)
    (hqueryRuntime : ∀ e : MachineData, optionalCpuEngine cpuStep ⟨e,queryEntry⟩ = queryRuntime ⟨e,queryEntry⟩)
    (hcodeDecision : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,5] →
      BytesAt e.dmem ((callPC+11)+5).toBitVec (openErrnoBytes ea eb ec ez) →
      optionalCpuEngine cpuStep ⟨e,((callPC+11)+5)+.ofNat off⟩ =
        stepWith (fetchG fsBase) ⟨e,((callPC+11)+5)+.ofNat off⟩)
    (hcodeTag : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem ((callPC+11)+16).toBitVec (openTagBytes large) →
      optionalCpuEngine cpuStep ⟨e,((callPC+11)+16)+.ofNat off⟩ =
        stepWith (fetchG fsBase) ⟨e,((callPC+11)+16)+.ofNat off⟩)
    (htQuery : queryEntry = (callPC+11)+5+rel32Offset qa qb qc qz)
    (hQueryEntry : queryEntry ≠ pc)
    (hQueryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime)
    (hLiveSlot : ∀ e, OpenLoopFrame owned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8 = some word)
    (hLiveCall : ∀ e returnPC, live e → live (nearCallData e returnPC)) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc = pc ∧ OpenLoopFrame owned d t.cpu.data ∧
        live t.cpu.data ∧ t.world = stream.advance) ⟨⟨d,pc⟩,stream⟩ := by
  have hbefore := open_attempt_frame_world cpuStep external owned errnoAddress available runtime
    d stream large fsBase pc callPC entry a b c z oldCall live
    hCallPC hcodeArgs hcodeCall hcodeResult hcArgs hcCall hcResult hResultOwned hCString ht hs
    hslot hseparate hentry hexternal hcontract havailable halign hextra hLiveFrame
  refine eventually_trans (worldWithCpu cpuStep external) _ _ ⟨⟨d,pc⟩,stream⟩ hbefore ?_
  intro s hsAttempt
  rcases s with ⟨⟨r,resultPC⟩,world⟩
  rcases hsAttempt with ⟨hworld,hpc,hframe,hlive,_,_,herrno⟩
  dsimp only at hworld hpc hframe hlive herrno
  subst world
  have hsign : stream.current.result.toBitVec.msb = true := by
    rw [hInterrupted]
    exact LinuxOpenReply.result_sign .interrupted
  have hpcQuery : resultPC = callPC+11 := by
    simpa only [hsign,↓reduceIte,Int64.add_assoc,show (5+6 : Int64)=11 by decide] using hpc
  clear hpc
  subst resultPC
  have hErrno : Mem.loadInt r.dmem errnoAddress.toBitVec 4 = some ((4 : UInt32).toNat : Int) := by
    simpa [hInterrupted,LinuxOpenReply.errorNumber] using herrno
  have hcQueryNew : BytesAt r.dmem (callPC+11).toBitVec [0xe8,qa,qb,qc,qz] :=
    bytesAt_frame hframe.memory (fun i hi => hQueryOwned i (by simpa using hi)) hcQuery
  have hcDecisionNew : BytesAt r.dmem ((callPC+11)+5).toBitVec (openErrnoBytes ea eb ec ez) :=
    bytesAt_frame hframe.memory (fun i hi => hDecisionOwned i (by simpa [openErrnoBytes] using hi)) hcDecision
  have hcTagNew : BytesAt r.dmem ((callPC+11)+16).toBitVec (openTagBytes large) :=
    bytesAt_frame hframe.memory (fun i hi => hTagOwned i (by simpa [openTagBytes] using hi)) hcTag
  have hTagNew : Mem.loadInt r.dmem (r.regs.rbp.toBitVec+7#64) 1 = some 249 := by
    rw [hframe.path]
    apply Eq.trans (loadInt_frame _ 1 hframe.memory ?_) hPathTag
    intro i hi
    have heq : i = 0 := by omega
    simpa only [heq,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hPathTagOwned
  have hOwnedNew (p : BitVec 64) (hp : owned p) : queryOwned p := hInclude p hp
  have hSeparateNew : ∀ p, queryOwned p → ∀ i, i < 8 → p ≠ r.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i := by
    simpa only [hframe.stack] using hQuerySeparate
  obtain ⟨queryWord,hqueryWord⟩ := hLiveSlot r hframe hlive
  have hQueryAlign : (nearCallData r ((callPC+11)+5)).regs.rsp.toNat % 16 = 8 := by
    simpa only [nearCallData,eqCallData,hframe.stack] using halign
  have hsQuery : callPC+11 ≠ pc := by
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      open_retry_point_ne large pc callPC hCallPC 0 (by decide)
  have hsDecision (off : Nat) (hoff : off ∈ [0,2,5]) : ((callPC+11)+5)+.ofNat off ≠ pc := by
    have hbound : 5+off < 32 := by simp at hoff; omega
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 5 : Int64)=5 by rfl] using
      open_retry_point_ne large pc callPC hCallPC (5+off) hbound
  have hsTag (off : Nat) (hoff : off ∈ [0,4]) : ((callPC+11)+16)+.ofNat off ≠ pc := by
    have hbound : 16+off < 32 := by simp at hoff; omega
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 16 : Int64)=16 by rfl] using
      open_retry_point_ne large pc callPC hCallPC (16+off) hbound
  let result : MachineState → Prop := fun t =>
    ErrnoLocationReturn queryOwned live errnoAddress (nearCallData r ((callPC+11)+5)) t
  have hrun : runsWith (optionalCpuEngine cpuStep) pc result 7 ⟨r,callPC+11⟩ := by
    refine open_errno_retry_loaded (optionalCpuEngine cpuStep) queryOwned live errnoAddress
      queryRuntime fsBase large r (callPC+11) queryEntry pc qa qb qc qz ea eb ec ez 4 queryWord 0 result
      (hcodeQuery r hcQueryNew) (hqueryRuntime _) hcodeDecision hcQueryNew hcDecisionNew htQuery
      hsQuery hQueryEntry hsDecision hqueryWord hSeparateNew
      (fun i hi => hOwnedNew _ (hDecisionOwned i hi)) hErrnoOwned hErrno
      (hLiveCall r _ hlive) hQueryAlign hQueryContract hLiveFrame
      hcodeTag hcTagNew (fun i hi => hOwnedNew _ (hTagOwned i hi))
      (hOwnedNew _ (by simpa only [hframe.path] using hPathTagOwned)) hTagNew hsTag ?_
    intro t hpc hreturn _ _
    have hpcFinal : t.pc = pc := by
      rw [show ((4 : UInt32).toBitVec == 4#32) = true by rfl] at hpc
      simpa only [open_retry_tag_target large pc callPC hCallPC,↓reduceIte] using hpc
    simpa only [runsWith,hpcFinal,↓reduceIte] using hreturn
  have hafter := runsWith_optional_world cpuStep external pc result 7 ⟨r,callPC+11⟩ stream.advance hrun
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hafter
  intro t ht
  rcases ht with ⟨hpc,hreturned,hworld⟩
  have hqueryFrame := ByteReturn.nearLoopFrame queryOwned r ((callPC+11)+5) _ _
    hreturned.frame hSeparateNew
  exact ⟨hpc,hframe.trans (hqueryFrame.mono hInclude),hreturned.live,hworld⟩

end Mochi.Machine.Mmap
