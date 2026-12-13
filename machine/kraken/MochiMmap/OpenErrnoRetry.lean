import MochiMmap.OpenErrnoPath
import MochiMmap.OpenTag

namespace Mochi.Machine.Mmap

/-- The errno failure path reaches the argument-preparation entry exactly
when errno is EINTR, preserving the caller and live-thread resources. -/
theorem open_errno_retry_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (errnoAddress : UInt64) (runtime : MachineState → Effects) (fsBase : BitVec 64) (large : Bool)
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
    (hcodeTag : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+16).toBitVec (openTagBytes large) →
      execute ⟨e,(pc+16)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+16)+.ofNat off⟩)
    (hcTag : BytesAt d.dmem (pc+16).toBitVec (openTagBytes large))
    (hTagOwned : ∀ i, i < 6 → owned ((pc+16).toBitVec+BitVec.ofNat 64 i))
    (hPathTagOwned : owned (d.regs.rbp.toBitVec+7#64))
    (hPathTag : Mem.loadInt d.dmem (d.regs.rbp.toBitVec+7#64) 1 = some 249)
    (hsTag : ∀ off : Nat, off ∈ [0,4] → (pc+16)+.ofNat off ≠ stop)
    (cont : ∀ t : MachineState,
      t.pc = (if number.toBitVec == 4#32 then openTagTarget large (pc+16)
        else pc+16+rel32Offset ea eb ec ez) →
      ErrnoLocationReturn owned available errnoAddress (nearCallData d (pc+5)) t →
      t.data.regs.rdi = number.toUInt64 → t.data.status.zf = (number.toBitVec == 4#32) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+7) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+5) ⟨d,pc⟩
  refine open_errno_path_loaded execute owned available errnoAddress runtime fsBase d pc entry stop
    a b c z ea eb ec ez number oldCall (fuel+2) post hcodeCall hruntime hcodeDecision
    hcCall hcDecision ht hsCall hsEntry hsDecision hslot hseparate hDecisionOwned hErrnoOwned
    hErrno havailable halign hcontract hAvailableFrame ?_
  intro t hpc hreturn hnumber hzero
  by_cases he : number = 4
  · subst number
    change t.pc = pc+16 at hpc
    have hcallFrame := nearCallData_memory owned d (pc+5) hseparate
    have hframe (p : BitVec 64) (hp : owned p) : t.data.dmem.get? p = d.dmem.get? p :=
      (hreturn.frame.memory p hp).trans (hcallFrame p hp)
    have hcTagNew : BytesAt t.data.dmem (pc+16).toBitVec (openTagBytes large) :=
      bytesAt_frame hframe (fun i hi => hTagOwned i (by simpa [openTagBytes] using hi)) hcTag
    have hrbp : t.data.regs.rbp = d.regs.rbp := hreturn.frame.rbp
    have hTagNew : Mem.loadInt t.data.dmem (t.data.regs.rbp.toBitVec+7#64) 1 = some 249 := by
      rw [hrbp]
      apply Eq.trans (loadInt_frame _ 1 hframe ?_) hPathTag
      intro i hi
      have heq : i = 0 := by omega
      simpa only [heq,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hPathTagOwned
    rcases t with ⟨r,returnPC⟩
    change returnPC = pc+16 at hpc
    subst returnPC
    refine open_tag_loaded execute large fsBase r (pc+16) stop fuel post
      hcodeTag hcTagNew hsTag hTagNew ?_
    let after := { r with status := StatusFlags.mk false true false true false false }
    have hafter : ErrnoLocationReturn owned available errnoAddress (nearCallData d (pc+5))
        ⟨after,openTagTarget large (pc+16)⟩ := by
      refine ⟨?_,hreturn.pointer,hAvailableFrame r after rfl rfl hreturn.live⟩
      exact ⟨rfl,hreturn.frame.memory,hreturn.frame.stack,hreturn.frame.rbx,hreturn.frame.rbp,
        hreturn.frame.r12,hreturn.frame.r13,hreturn.frame.r14,hreturn.frame.r15⟩
    exact cont ⟨after,openTagTarget large (pc+16)⟩ rfl hafter hnumber rfl
  · have hb : (number.toBitVec == 4#32) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hbits
      exact he (UInt32.toBitVec_inj.mp hbits)
    apply runsWith_fuel_mono (n := fuel) (by omega)
    apply cont t ?_ hreturn hnumber hzero
    simpa only [hb,Bool.false_eq_true,↓reduceIte] using hpc

end Mochi.Machine.Mmap
