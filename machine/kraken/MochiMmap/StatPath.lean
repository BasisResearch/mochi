import MochiMmap.StatRuntime
import MochiMmap.StatResult
import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- The actual fstat CALL, supplied Linux effect and fetched int-result
decision preserve the returned file size or errno and selected caller frame. -/
theorem fstat_path_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress size : UInt64) (fd : UInt32) (runtime : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcodeCall : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2] →
      BytesAt e.dmem (pc+5).toBitVec (statResultBytes large) →
      execute ⟨e,(pc+5)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩)
    (hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (pc+5).toBitVec (statResultBytes large))
    (ht : entry = pc+5+rel32Offset a b c z) (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hsResult : ∀ off : Nat, off ∈ [0,2] → (pc+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hResultOwned : ∀ i, i < 8 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hfd : (nearCallData d (pc+5)).regs.rdi.toUInt32 = fd)
    (hcontract : FstatContract owned available live errnoAddress size fd entry runtime)
    (hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer)
    (cont : ∀ t : MachineState,
      t.pc = (if t.data.regs.rax.toBitVec.take 32 == 0#32 then pc+13
        else statResultTarget large (pc+5)) →
      FstatReturn owned live errnoAddress size (nearCallData d (pc+5)) t →
      t.data.status.zf = (t.data.regs.rax.toBitVec.take 32 == 0#32) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+2) ⟨d,pc⟩
  refine fstat_call_loaded execute owned available live errnoAddress size fd runtime
    d pc entry stop a b c z oldCall (fuel+2) post hcodeCall hruntime hcCall ht
    hsCall hsEntry hslot havailable halign hfd hcontract ?_
  intro t hpc hreturn
  have hcallFrame := nearCallData_memory owned d (pc+5) hseparate
  have hframe (p : BitVec 64) (hp : owned p) : t.data.dmem.get? p = d.dmem.get? p :=
    (hreturn.frame.memory p hp).trans (hcallFrame p hp)
  have hcResultNew : BytesAt t.data.dmem (pc+5).toBitVec (statResultBytes large) :=
    bytesAt_frame hframe (fun i hi => hResultOwned i (by simpa [statResultBytes] using hi)) hcResult
  rcases t with ⟨r,returnPC⟩
  change returnPC = pc+5 at hpc
  subst returnPC
  refine stat_result_loaded execute large fsBase r (pc+5) stop fuel post
    hcodeResult hcResultNew hsResult ?_
  intro af
  let after := { r with status := StatusFlags.from_result (r.regs.rax.toBitVec.take 32) ⟨false,af,false⟩ }
  let next := if r.regs.rax.toBitVec.take 32 == 0#32 then (pc+5)+8
    else statResultTarget large (pc+5)
  have hafter : FstatReturn owned live errnoAddress size (nearCallData d (pc+5)) ⟨after,next⟩ := by
    refine ⟨?_,hLiveFrame r after rfl rfl hreturn.live,hreturn.outcome⟩
    exact ⟨rfl,hreturn.frame.memory,hreturn.frame.stack,hreturn.frame.rbx,hreturn.frame.rbp,
      hreturn.frame.r12,hreturn.frame.r13,hreturn.frame.r14,hreturn.frame.r15⟩
  exact cont ⟨after,next⟩
    (by simp only [after,next,Int64.add_assoc,show (5+8 : Int64)=13 by decide])
    hafter rfl

end Mochi.Machine.Mmap
