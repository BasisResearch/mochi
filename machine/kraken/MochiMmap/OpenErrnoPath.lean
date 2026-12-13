import MochiMmap.ErrnoLocation
import MochiMmap.OpenErrno

namespace Mochi.Machine.Mmap

/-- The real errno-location CALL, supplied locator and fetched errno decision
compose in five steps. The exact errno, TLS pointer and selected caller frame
reach either the retry checkpoint or terminal-error branch. -/
theorem open_errno_path_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (errnoAddress : UInt64) (runtime : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc entry stop : Int64)
    (a b c z ea eb ec ez : UInt8) (number : UInt32) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcodeCall : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hcodeDecision : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,2,5] →
      BytesAt e.dmem (pc+5).toBitVec (openErrnoBytes ea eb ec ez) →
      execute ⟨e,(pc+5)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩)
    (hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (hcDecision : BytesAt d.dmem (pc+5).toBitVec (openErrnoBytes ea eb ec ez))
    (ht : entry = pc+5+rel32Offset a b c z) (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hsDecision : ∀ off : Nat, off ∈ [0,2,5] → (pc+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hDecisionOwned : ∀ i, i < 11 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hErrnoOwned : ∀ i, i < 4 → owned (errnoAddress.toBitVec+BitVec.ofNat 64 i))
    (hErrno : Mem.loadInt d.dmem errnoAddress.toBitVec 4 = some (number.toNat : Int))
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hcontract : ErrnoLocationContract owned available errnoAddress entry runtime)
    (hAvailableFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → available e → available newer)
    (cont : ∀ t : MachineState,
      t.pc = (if number.toBitVec == 4#32 then pc+16 else pc+16+rel32Offset ea eb ec ez) →
      ErrnoLocationReturn owned available errnoAddress (nearCallData d (pc+5)) t →
      t.data.regs.rdi = number.toUInt64 → t.data.status.zf = (number.toBitVec == 4#32) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+3)+2) ⟨d,pc⟩
  refine errno_location_call_loaded execute owned available errnoAddress runtime d pc entry stop
    a b c z oldCall (fuel+3) post hcodeCall hruntime hcCall ht hsCall hsEntry hslot
    havailable halign hcontract ?_
  intro t hpc hreturn
  have hcallFrame := nearCallData_memory owned d (pc+5) hseparate
  have hframe (p : BitVec 64) (hp : owned p) : t.data.dmem.get? p = d.dmem.get? p :=
    (hreturn.frame.memory p hp).trans (hcallFrame p hp)
  have hcDecisionNew : BytesAt t.data.dmem (pc+5).toBitVec (openErrnoBytes ea eb ec ez) :=
    bytesAt_frame hframe (fun i hi => hDecisionOwned i (by simpa [openErrnoBytes] using hi)) hcDecision
  have hErrnoNew : Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some (number.toNat : Int) := by
    rw [hreturn.pointer]
    exact (loadInt_frame _ 4 hframe hErrnoOwned).trans hErrno
  rcases t with ⟨r,returnPC⟩
  change returnPC = pc+5 at hpc
  subst returnPC
  refine open_errno_loaded execute fsBase r (pc+5) stop ea eb ec ez number fuel post
    hcodeDecision hcDecisionNew hsDecision hErrnoNew ?_
  intro status hz
  let after := { r with regs := { r.regs with rdi := .ofBitVec (number.toBitVec.zeroExtend 64) },status := status }
  have hafter : ErrnoLocationReturn owned available errnoAddress (nearCallData d (pc+5))
      ⟨after,if number.toBitVec == 4#32 then (pc+5)+11 else (pc+5)+11+rel32Offset ea eb ec ez⟩ := by
    refine ⟨?_,hreturn.pointer,hAvailableFrame r after rfl rfl hreturn.live⟩
    exact ⟨rfl,hreturn.frame.memory,hreturn.frame.stack,hreturn.frame.rbx,hreturn.frame.rbp,
      hreturn.frame.r12,hreturn.frame.r13,hreturn.frame.r14,hreturn.frame.r15⟩
  have hfinish := cont
    ⟨after,if number.toBitVec == 4#32 then (pc+5)+11 else (pc+5)+11+rel32Offset ea eb ec ez⟩
    (by simp only [Int64.add_assoc,show (5+11 : Int64)=16 by decide]) hafter rfl hz
  exact hfinish

end Mochi.Machine.Mmap
