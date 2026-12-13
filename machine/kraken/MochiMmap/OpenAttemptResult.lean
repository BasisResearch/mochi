import MochiMmap.Stack
import MochiMmap.OpenCallWorld
import MochiMmap.OpenResult
import MochiMmap.CodeBoundary

namespace Mochi.Machine.Mmap

/-- Exact state after the constructor copies and tests the libc int result. -/
def openResultData (d : MachineData) (reply : LinuxOpenReply) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with rbx := .ofBitVec (reply.result.toBitVec.zeroExtend 64) }
    status := StatusFlags.from_result reply.result.toBitVec ⟨false,af,false⟩ }

theorem open_result_data_eq (d : MachineData) (reply : LinuxOpenReply) (af : Bool)
    (h : d.regs.rax.toBitVec.take 32 = reply.result.toBitVec) :
    openResultData d reply af =
      { d with
        regs := { d.regs with rbx := .ofBitVec ((d.regs.rax.toBitVec.take 32).zeroExtend 64) }
        status := StatusFlags.from_result (d.regs.rax.toBitVec.take 32) ⟨false,af,false⟩ } := by
  simp only [openResultData,h]

/-- The actual open CALL, complete supplied libc effects and three result
instructions consume one response and reach its correct continuation.
The witness retains the full library frame and supplied ambient resources. -/
theorem open_attempt_result_world (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (large : Bool) (fsBase : BitVec 64)
    (pc entry : Int64) (a b c z : UInt8) (oldCall : Int) (extra : MachineState → Prop)
    (hcodeCall : optionalCpuEngine cpuStep ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,4] →
      BytesAt e.dmem (pc+5).toBitVec (openResultBytes large) →
      optionalCpuEngine cpuStep ⟨e,(pc+5)+.ofNat off⟩ =
        stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩)
    (hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (pc+5).toBitVec (openResultBytes large))
    (hResultOwned : ∀ i, i < 6 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ entry)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hentry : cpuStep ⟨nearCallData d (pc+5),entry⟩ = none)
    (hexternal : ∀ post, external ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post =
      libcOpenExternal runtime ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post)
    (hsummary : (runtime stream.current ⟨nearCallData d (pc+5),entry⟩).All
      (fun t => t.pc = pc+5 ∧
        LibcOpenReturn owned errnoAddress (nearCallData d (pc+5)) stream.current t ∧ extra t)) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.world = stream.advance ∧
        t.cpu.pc = (if stream.current.result.toBitVec.msb then (pc+5)+6
          else openResultTarget large (pc+5)) ∧
        ∃ returned : MachineState, ∃ af : Bool,
          returned.pc = pc+5 ∧
          LibcOpenReturn owned errnoAddress (nearCallData d (pc+5)) stream.current returned ∧
          extra returned ∧ t.cpu.data = openResultData returned.data stream.current af)
      ⟨⟨d,pc⟩,stream⟩ := by
  let boundary := if stream.current.result.toBitVec.msb then (pc+5)+6 else openResultTarget large (pc+5)
  have hbefore := libc_open_call_world_with cpuStep external runtime d stream pc entry a b c z oldCall
    (fun t => LibcOpenReturn owned errnoAddress (nearCallData d (pc+5)) stream.current t ∧ extra t)
    hcodeCall hcCall ht hs hslot hentry hexternal hsummary
  refine eventually_trans (worldWithCpu cpuStep external) _ _ ⟨⟨d,pc⟩,stream⟩ hbefore ?_
  intro s hs
  rcases s with ⟨⟨r,returnPC⟩,world⟩
  rcases hs with ⟨hpc,⟨hreturn,hextra⟩,hworld⟩
  dsimp only at hpc hworld
  subst returnPC
  subst world
  have hcallFrame := nearCallData_memory owned d (pc+5) hseparate
  have hframe (p : BitVec 64) (hp : owned p) : r.dmem.get? p = d.dmem.get? p :=
    (hreturn.frame.memory p hp).trans (hcallFrame p hp)
  have hcResultNew : BytesAt r.dmem (pc+5).toBitVec (openResultBytes large) :=
    bytesAt_frame hframe (fun i hi => hResultOwned i (by simpa [openResultBytes] using hi)) hcResult
  have hsResult (off : Nat) (hoff : off ∈ [0,2,4]) : (pc+5)+.ofNat off ≠ boundary := by
    have hfit : ∀ i ∈ ([0,2,4] : List Nat), i < 6 := by decide
    have ho := hfit off hoff
    unfold boundary
    split
    · exact code_offset_ne (pc+5) off 6 ho (by decide)
    · cases large with
      | false => simpa [openResultTarget] using code_offset_ne (pc+5) off 89 (by omega) (by decide)
      | true => simpa [openResultTarget] using code_offset_ne (pc+5) off 88 (by omega) (by decide)
  have hrun : runsWith (optionalCpuEngine cpuStep) boundary
      (fun t => ∃ af : Bool, t.data = openResultData r stream.current af) 3 ⟨r,pc+5⟩ := by
    refine open_result_loaded (optionalCpuEngine cpuStep) large fsBase r (pc+5) boundary 0 _
      hcodeResult hcResultNew hsResult ?_
    intro af
    have hpcNext : (if (r.regs.rax.toBitVec.take 32).msb then (pc+5)+6
        else openResultTarget large (pc+5)) = boundary := by
      simp only [boundary,hreturn.value]
    rw [hpcNext]
    simp only [runsWith,↓reduceIte]
    exact ⟨af,(open_result_data_eq r stream.current af hreturn.value).symm⟩
  have hafter := runsWith_optional_world cpuStep external boundary
    (fun t => ∃ af : Bool, t.data = openResultData r stream.current af) 3 ⟨r,pc+5⟩ stream.advance hrun
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hafter
  intro t ht
  rcases ht with ⟨hpc,⟨af,hdata⟩,hworld⟩
  exact ⟨hworld,hpc,⟨r,pc+5⟩,af,rfl,hreturn,hextra,hdata⟩

end Mochi.Machine.Mmap
