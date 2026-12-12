import MochiMmap.NatRuntime
import MochiMmap.U64Big

namespace Mochi.Machine.Mmap

/-- Three verified C instructions followed by one explicit runtime summary. -/
theorem u64_big_convert (execute : MachineState → Effects) (d : MachineData)
    (base entry stop : Int64) (post : MachineState → Prop)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hfetch : fetchC d.dmem (base+324) = some ⟨5, .branch none entry⟩)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (h324 : base + 324 ≠ stop) (hentry : entry ≠ stop)
    (hv : 2^63 ≤ d.regs.rdi.toNat)
    (hcall : ∀ f : MachineData, WordFrame d f → f.regs.rdi = d.regs.rdi →
      (execute ⟨f, entry⟩).All (fun t => t.pc = stop ∧ post t)) :
    runsWith execute stop post 4 ⟨d, base+106⟩ := by
  refine runsWith_step (hexec.code _ 106 (by decide))
    (hs 106 (by decide)) (u64_fetch_106 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 109 (by decide))
    (hs 109 (by decide)) (u64_fetch_109 base hc) ?_
  simp_mmap_at
  have hsign : d.regs.rdi.toBitVec.msb = true := by
    simp [BitVec.msb_eq_decide, hv]
  simp only [hsign, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.tail _) h324 hfetch ?_
  simp_mmap_at
  apply runsWith_summary hentry
  apply effects_all_mono _ (fun t => t.pc = stop ∧ post t)
  · intro t ht
    simpa only [runsWith, ht.1, ↓reduceIte] using ht.2
  · apply hcall
    · constructor <;> rfl
    · rfl

/-- The complete compiled u64 entry point returns the existing Lean Nat value,
under the separately supplied standard-runtime conversion contract. The bound
counts C instructions and a runtime call as one explicit summary step. -/
theorem u64_refines_runtime (abi : NatABI) (owned : BitVec 64 → Prop)
    (available : DataMem → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i : Nat) (d : MachineData) (base entry stop : Int64)
    (map payload : UInt64) (a b c e : UInt8)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (ht : BytesAt d.dmem (base+324).toBitVec [0xe9,a,b,c,e])
    (target : entry = base+329+rel32Offset a b c e)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hstop324 : base+324 ≠ stop)
    (hr : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ entry)
    (hentry324 : base+324 ≠ entry) (hentry : entry ≠ stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt)
    (halign : d.regs.rsp.toNat % 16 = 8) (havailable : available d.dmem)
    (hcontract : Uint64NatContract abi owned available entry runtime) :
    runsWith (withRuntime entry runtime) stop (NatReturn abi owned d (m.u64 i))
      128 ⟨d, base⟩ := by
  have hexec := U64Executor.runtime base entry runtime hr hentry324
  by_cases hv : m.u64 i < 2^63
  · apply runsWith_post_mono (h := u64_scalar_refines_exec (withRuntime entry runtime)
      m i d base stop map payload hexec hc hs hm ha hv hret)
    intro t ht
    exact NatReturn.ofScalar abi owned hv ht
  · have hlarge : 2^63 ≤ m.u64 i := by omega
    have hin : i + 8 ≤ m.model.size := by
      apply Classical.byContradiction
      intro hn
      have hz : m.u64 i = 0 := by simp [u64_body, Mochi.Disk.rdU64, hn]
      omega
    have hn : m.model.size.toUInt64.toNat = m.model.size := by
      have hsize := hm.1
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hi : i < 2^63 := by have hsize := hm.1; omega
    apply u64_word_returns_exec (execute := withRuntime entry runtime) (hexec := hexec)
      (map := map) (payload := payload) (size := m.model.size.toUInt64)
      (byte := fun k => m.model[k.toNat]?.getD 0) (i := i) (fuel := 8)
    · exact hc
    · intro pc hp
      exact hs pc (by omega)
    · exact hm.2
    · exact ha.odd8 hi
    · exact (ha.scalar hi).2
    · simpa only [hn] using hm.1
    · simpa only [hn] using hin
    · intro f hf hword
      have he : f.regs.rdi.toNat = m.u64 i := by
        have hx := congrArg BitVec.toNat hword
        rw [wordBits_rdU64 m.model i hm.1 hin] at hx
        simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (rdU64_bound m.model i), u64_body] using hx
      have hcode : BytesAt f.dmem base.toBitVec u64Bytes := by simpa only [hf.memory] using hc
      have htail : BytesAt f.dmem (base+324).toBitVec [0xe9,a,b,c,e] := by
        simpa only [hf.memory] using ht
      apply runsWith_fuel_mono (n := 4) (by decide)
      apply u64_big_convert (withRuntime entry runtime) f base entry stop _ hexec
        hcode (u64_runtime_fetch base entry a b c e htail target) hs hstop324 hentry (by omega)
      intro g hg harg
      rw [withRuntime_call entry runtime ⟨g, entry⟩ rfl]
      have hmem : g.dmem = d.dmem := hg.memory.trans hf.memory
      have hstack : g.regs.rsp = d.regs.rsp := hg.stack.trans hf.stack
      have hvalue : g.regs.rdi.toNat = m.u64 i := by simpa only [harg] using he
      have hresource : available g.dmem := by simpa only [hmem] using havailable
      have hsp : g.regs.rsp.toNat % 16 = 8 := by simpa only [hstack] using halign
      have hreturn : Mem.loadInt g.dmem g.regs.rsp.toBitVec 8 = some stop.toInt := by
        simpa only [hmem, hstack] using hret
      have hcall := hcontract g stop hresource hsp (by omega) hreturn
      apply effects_all_mono _ _ _ ?_ hcall
      intro t ht
      refine ⟨ht.1, ?_⟩
      have hresult := ht.2
      rw [hvalue] at hresult
      exact NatReturn.frame (hf.trans hg) hresult

end Mochi.Machine.Mmap
