import MochiMmap.StatPath
import MochiMmap.MallocPhase

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Exact machine data after the emitted fstat result test. -/
def statDecisionData (d : MachineData) (af : Bool) : MachineData :=
  { d with status := StatusFlags.from_result (d.regs.rax.toBitVec.take 32) ⟨false,af,false⟩ }

/-- Every result instruction precedes the exact success or error boundary. -/
theorem stat_result_outside (large succeeded : Bool) (pc : Int64) (off : Nat)
    (h : off ∈ [0,2]) :
    pc+Int64.ofNat off ≠ if succeeded then pc+8 else statResultTarget large pc := by
  cases succeeded with
  | true =>
    simpa only [ite_true,show (Int64.ofNat 8 : Int64)=8 by rfl] using
      code_offset_ne pc off 8 (by simp at h; omega) (by decide)
  | false =>
    cases large with
    | false =>
      simpa only [statResultTarget,Bool.false_eq_true,ite_false] using
        code_offset_ne pc off 262 (by simp at h; omega) (by decide)
    | true =>
      simpa only [statResultTarget,ite_true,Bool.false_eq_true,ite_false] using
        code_offset_ne pc off 268 (by simp at h; omega) (by decide)

/-- Actual code, writable stat resources and finite native fstat effects. -/
structure FstatWorldInputs (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64) (fd : UInt32) where
  available : MachineData → Prop
  live : MachineData → Prop
  errnoAddress : UInt64
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  callCode : optionalCpuEngine cpuStep ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩
  callBytes : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z]
  runtimeCode : optionalCpuEngine cpuStep ⟨nearCallData d (pc+5),entry⟩=
    runtime ⟨nearCallData d (pc+5),entry⟩
  target : entry=pc+5+rel32Offset a b c z
  entryDistinct : entry ≠ pc+5
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData d (pc+5))
  aligned : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  descriptor : (nearCallData d (pc+5)).regs.rdi.toUInt32=fd
  contract : FstatContract owned available live errnoAddress size fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  resultOwned : ∀ i, i < 8 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  resultBytes : BytesAt d.dmem (pc+5).toBitVec (statResultBytes large)
  resultCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2] →
    BytesAt e.dmem (pc+5).toBitVec (statResultBytes large) →
    optionalCpuEngine cpuStep ⟨e,(pc+5)+.ofNat off⟩=
      stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩

/-- The actual CALL and result branch retain both native file-size or errno outcomes. -/
theorem FstatWorldInputs.classify {World : Type}
    (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (size : UInt64) (fd : UInt32)
    (inputs : FstatWorldInputs cpuStep owned large fsBase d pc size fd)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ e af,
        t.cpu.data=statDecisionData e af ∧
        t.cpu.pc=(if e.regs.rax.toBitVec.take 32 == 0#32 then (pc+5)+8
          else statResultTarget large (pc+5)) ∧
        FstatReturn owned inputs.live inputs.errnoAddress size (nearCallData d (pc+5)) ⟨e,pc+5⟩ ∧
        (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  have hCall : runsWith (optionalCpuEngine cpuStep) (pc+5)
      (FstatReturn owned inputs.live inputs.errnoAddress size (nearCallData d (pc+5))) 2 ⟨d,pc⟩ := by
    apply fstat_call_loaded (optionalCpuEngine cpuStep) owned inputs.available inputs.live
      inputs.errnoAddress size fd inputs.runtime d pc inputs.entry (pc+5) inputs.a inputs.b inputs.c inputs.z
      inputs.oldCall 0 _ inputs.callCode inputs.runtimeCode inputs.callBytes inputs.target
      (by simpa only [Int64.add_zero,show (Int64.ofNat 0 : Int64)=0 by rfl,
        show (Int64.ofNat 5 : Int64)=5 by rfl] using code_offset_ne pc 0 5 (by decide) (by decide))
      inputs.entryDistinct inputs.slot inputs.ready inputs.aligned inputs.descriptor inputs.contract
    intro t hp hReturn
    simpa only [runsWith,hp,ite_true] using hReturn
  have hCalled := runsWith_optional_world cpuStep external (pc+5) _ 2 ⟨d,pc⟩ world hCall
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCalled ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,hReturn,hw⟩
  dsimp only at hPC hReturn hw
  subst w nextPC
  have nearFrame := nearCallData_memory owned d (pc+5) inputs.separate
  have frame : ∀ p, owned p → e.dmem.get? p=d.dmem.get? p :=
    fun p hp => (hReturn.frame.memory p hp).trans (nearFrame p hp)
  have hBytes : BytesAt e.dmem (pc+5).toBitVec (statResultBytes large) :=
    bytesAt_frame frame (fun i hi => inputs.resultOwned i (by simpa [statResultBytes] using hi)) inputs.resultBytes
  have hDecision : runsWith (optionalCpuEngine cpuStep)
      (if e.regs.rax.toBitVec.take 32 == 0#32 then (pc+5)+8 else statResultTarget large (pc+5))
      (fun t => ∃ af, t.data=statDecisionData e af) 2 ⟨e,pc+5⟩ := by
    apply stat_result_loaded (optionalCpuEngine cpuStep) large fsBase e (pc+5) _ 0 _
      inputs.resultCode hBytes
      (fun off h => stat_result_outside large (e.regs.rax.toBitVec.take 32 == 0#32) (pc+5) off h)
    intro af
    simp only [runsWith,ite_true]
    exact ⟨af,rfl⟩
  have hDecided := runsWith_optional_world cpuStep external _ _ 2 ⟨e,pc+5⟩ world hDecision
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hDecided
  intro t ht
  rcases ht with ⟨hp,⟨af,hData⟩,hw⟩
  exact ⟨e,af,hData,hp,hReturn,frame,hw⟩

end Mochi.Machine.Mmap
