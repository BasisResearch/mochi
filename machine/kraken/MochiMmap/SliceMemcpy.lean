import MochiMmap.NearCall
import MochiMmap.MemcpySummary
import MochiMmap.MemcpyFrame
import MochiMmap.SlicePayloadCorrect

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The real CALL, a supplied standard-libc memcpy summary and the real reload
reach the epilogue with the exact copied suffix and restored output pointer. -/
theorem slice_memcpy_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (base entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot spillWord : Int) (source : Nat → UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hcallCode : execute ⟨d,base+201⟩ = stepWith fetchF ⟨d,base+201⟩)
    (hruntime : execute ⟨nearCallData d (base+206),entry⟩ = runtime ⟨nearCallData d (base+206),entry⟩)
    (hreloadCode : ∀ r : MachineData, BytesAt r.dmem (base+206).toBitVec slicePayloadReloadBytes →
      execute ⟨r,base+206⟩ = stepWith fetchF ⟨r,base+206⟩)
    (hc : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,f])
    (ht : entry = base+206+rel32Offset a b c f)
    (hsCall : base+201 ≠ stop) (hsEntry : entry ≠ stop) (hsReload : base+206 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+206)))
    (halign : (nearCallData d (base+206)).regs.rsp.toNat % 16 = 8)
    (hcode : BytesAt (nearCallData d (base+206)).dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcodeOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hspill : Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rsp.toBitVec+8#64) 8 = some spillWord)
    (hspillOwned : ∀ j, j < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j))
    (hread : ∀ j, j < d.regs.rdx.toNat → Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (source j).toNat)
    (hwrite : ∀ j, j < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old)
    (hseparate : ∀ i, i < d.regs.rdx.toNat → ∀ j, j < d.regs.rdx.toNat →
      d.regs.rsi.toBitVec+BitVec.ofNat 64 i ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hprotected : ∀ p, owned p → ∀ j, j < d.regs.rdx.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hcontract : MemcpyContract owned available entry runtime)
    (cont : ∀ e : MachineData,
      MemcpyReturn owned (nearCallData d (base+206)) source ⟨e,base+211⟩ →
      e.regs.rcx.toBitVec = BitVec.ofInt 64 spillWord →
      runsWith execute stop post fuel ⟨e,base+211⟩) :
    runsWith execute stop post (fuel+3) ⟨d,base+201⟩ := by
  refine near_call_continue execute
    d (base+201) entry stop a b c f oldCallSlot (fuel+2) post hcallCode hc ?_ hsCall hslot ?_
  · simpa only [Int64.add_assoc,show (201+5:Int64)=206 by rfl] using ht
  · simp only [Int64.add_assoc,show (201+5:Int64)=206 by rfl]
    obtain ⟨word,hword,hreturnPC⟩ := nearCallData_returnPC d (base+206)
    apply runsWith_summary hsEntry
    rw [hruntime]
    have hcall := hcontract (nearCallData d (base+206)) (base+206) word source
      havailable halign hword hreturnPC hread hwrite hseparate hprotected
    apply effects_all_mono _ _ _ ?_ hcall
    intro t ht
    rcases ht with ⟨hpc,hret⟩
    rcases t with ⟨r,pc⟩
    dsimp only at hpc
    subst pc
    have hcReload := bytesAt_frame hret.memory hcodeOwned hcode
    have hsp : r.regs.rsp.toBitVec = d.regs.rsp.toBitVec := by
      have h := hret.stack
      change r.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
      rw [UInt64.toBitVec_sub] at h
      change r.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
      simpa only [BitVec.sub_add_cancel] using h
    have hslotReload : Mem.loadInt r.dmem (r.regs.rsp.toBitVec+8#64) 8 = some spillWord := by
      rw [hsp,loadInt_frame _ _ hret.memory hspillOwned]
      exact hspill
    refine slice_payload_reload execute
      r base stop spillWord fuel post ?_ hcReload hsReload hslotReload ?_
    · exact hreloadCode r hcReload
    · intro e hm _ hr
      apply cont e (hret.rcx_frame (.ofBitVec (BitVec.ofInt 64 spillWord)) hm hr)
      rw [hr]

/-- The mixed single-runtime dispatcher instantiates the loaded execution theorem. -/
theorem slice_memcpy_continue (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (base entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot spillWord : Int) (source : Nat → UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,f])
    (ht : entry = base+206+rel32Offset a b c f)
    (hcallPC : base+201 ≠ entry) (hreloadPC : base+206 ≠ entry)
    (hsCall : base+201 ≠ stop) (hsEntry : entry ≠ stop) (hsReload : base+206 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+206)))
    (halign : (nearCallData d (base+206)).regs.rsp.toNat % 16 = 8)
    (hcode : BytesAt (nearCallData d (base+206)).dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcodeOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hspill : Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rsp.toBitVec+8#64) 8 = some spillWord)
    (hspillOwned : ∀ j, j < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j))
    (hread : ∀ j, j < d.regs.rdx.toNat → Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (source j).toNat)
    (hwrite : ∀ j, j < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old)
    (hseparate : ∀ i, i < d.regs.rdx.toNat → ∀ j, j < d.regs.rdx.toNat →
      d.regs.rsi.toBitVec+BitVec.ofNat 64 i ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hprotected : ∀ p, owned p → ∀ j, j < d.regs.rdx.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hcontract : MemcpyContract owned available entry runtime)
    (cont : ∀ e : MachineData,
      MemcpyReturn owned (nearCallData d (base+206)) source ⟨e,base+211⟩ →
      e.regs.rcx.toBitVec = BitVec.ofInt 64 spillWord →
      runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop post fuel ⟨e,base+211⟩) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop post (fuel+3) ⟨d,base+201⟩ := by
  have hfirst : d.dmem.get? (base+201).toBitVec = some 0xe8 := by
    simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
  have hscalar : stepLegacyVectorUsing fetchF ⟨d,base+201⟩ = stepWith fetchF ⟨d,base+201⟩ := by
    generalize hpc : base+201 = pc at hfirst ⊢
    exact stepLegacy_nonprefix fetchF ⟨d,pc⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  have hdispatch : runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨d,base+201⟩ =
      stepWith fetchF ⟨d,base+201⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨d,base+201⟩ hcallPC]
    exact hscalar
  refine slice_memcpy_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    owned available runtime d base entry stop a b c f oldCallSlot spillWord source fuel post
    hdispatch (runtimeEngine_call _ entry runtime ⟨nearCallData d (base+206),entry⟩ rfl) ?_
    hc ht hsCall hsEntry hsReload hslot havailable halign hcode hcodeOwned hspill hspillOwned
    hread hwrite hseparate hprotected hcontract cont
  intro r hbytes
  rw [runtimeEngine_code _ entry runtime ⟨r,base+206⟩ hreloadPC]
  exact slice_payload_reload_scalar r base hbytes

end Mochi.Machine.Mmap
