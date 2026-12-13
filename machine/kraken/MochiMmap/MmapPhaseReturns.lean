import MochiMmap.MmapPhase

namespace Mochi.Machine.Mmap

/-- Physical success and chosen-footprint failure proofs yield the original mmap phase result. -/
theorem MmapWorldInputs.complete_with_returns {World : Type}
    (cpuStep : MachineState → Option Effects) (owned mapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (bytes : ByteArray) (fd : UInt32)
    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MmapWorldInputs cpuStep mapOwned false fsBase d pc bytes fd)
    (callerInclude : ∀ p, owned p → mapOwned p)
    (success : ∀ af t, t.pc=pc+36 →
      LibcMmapReturn mapOwned inputs.live inputs.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
      t.data.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 →
      runsWith (optionalCpuEngine cpuStep) stop
        (fun final => ∃ object, MappedIOObjectReturn owned t.data.dmem caller object classPointer t.data.regs.r13
          t.data.regs.rax d.regs.r12 (fun i => bytes[i.toNat]?.getD 0) final) 62 ⟨t.data,pc+36⟩)
    (failure : ∀ af t (number : UInt32), t.pc=mmapResultTarget false (pc+26) →
      LibcMmapReturn mapOwned inputs.live inputs.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
      t.data.regs.rax.toBitVec=0xffffffffffffffff#64 → 0 < number.toNat → number.toNat < 2^31 →
      Mem.loadInt t.data.dmem inputs.errnoAddress.toBitVec 4=some (number.toNat : Int) →
      runsWith (optionalCpuEngine cpuStep) stop
        (fun final => ∃ value, IOObjectReturn owned t.data.dmem caller true value final ∧
          rep final.data.dmem value number path) 34 ⟨t.data,mmapResultTarget false (pc+26)⟩)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.classify cpuStep mapOwned false fsBase d pc bytes fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨af,hpc,hReturn,hzf,hworld⟩
  dsimp only at hpc hReturn hzf hworld
  subst w
  have hfMap := hReturn.args_frame mapOwned inputs.live inputs.errnoAddress bytes d (pc+26)
    af ⟨e,nextPC⟩ inputs.hseparate
  have hf := hfMap.mono callerInclude
  rcases hReturn.outcome with ⟨hFailed,number,hPositive,hSigned,hErrno⟩ | ⟨hSuccess,hRead,hApart⟩
  · have hNext : nextPC=mmapResultTarget false (pc+26) := by
      change e.regs.rax.toBitVec = 0xffffffffffffffff#64 at hFailed
      rw [hFailed] at hpc
      simpa only [beq_self_eq_true,ite_true] using hpc
    subst nextPC
    have hTail := failure af _ number rfl hReturn hFailed hPositive hSigned hErrno
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 34
      ⟨e,mmapResultTarget false (pc+26)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hpc,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame hf.memory,hRep⟩,hw⟩
  · change e.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 at hSuccess
    have hFalse : (e.regs.rax.toBitVec == 0xffffffffffffffff#64)=false := by simp [hSuccess]
    have hNext : nextPC=pc+36 := by simpa only [hFalse,Bool.false_eq_true,ite_false] using hpc
    subst nextPC
    have hTail := success af _ rfl hReturn hSuccess
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 62 ⟨e,pc+36⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨object,hObject⟩,hw⟩
    have hMap : e.regs.r13=d.regs.r13 := hf.r13
    refine ⟨hpc,Or.inl ⟨object,e.regs.rax,?_⟩,hw⟩
    simpa only [hMap] using hObject.memory_frame hf.memory

end Mochi.Machine.Mmap

