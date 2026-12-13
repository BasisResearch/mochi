import MochiMmap.MapInitWorld

namespace Mochi.Machine.Mmap

/-- Physical empty and nonempty continuations preserve the original initialized-map result. -/
theorem MapInitInputs.complete_with_returns {World : Type}
    (cpuStep : MachineState → Option Effects) (owned initOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (size : UInt64)
    (bytes : ByteArray) (classPointer : UInt64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MapInitInputs cpuStep initOwned false fsBase d pc size)
    (callerInclude : ∀ p, owned p → initOwned p)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (empty : ∀ af, size.toBitVec=0#64 →
      (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
      runsWith (optionalCpuEngine cpuStep) stop
        (fun final => ∃ object, MappedIOObjectReturn owned (mapAllocatedData d size af).dmem caller object
          classPointer (mapAllocatedData d size af).regs.r13 0 size (fun i => bytes[i.toNat]?.getD 0) final)
        37 ⟨mapAllocatedData d size af,mapAllocInitTarget false pc⟩)
    (mapped : ∀ af, size.toBitVec ≠ 0#64 →
      (∀ p, initOwned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p) →
      Eventually (worldWithCpu cpuStep external)
        (fun final => final.cpu.pc=stop ∧
          MmapPhaseResult owned (mapAllocatedData d size af).dmem caller classPointer
            (mapAllocatedData d size af).regs.r13 size bytes rep path final.cpu ∧ final.world=world)
        ⟨⟨mapAllocatedData d size af,pc+21⟩,world⟩) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 size bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hInit := inputs.initialize cpuStep initOwned false fsBase d pc size external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hInit ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨hPC,⟨af,hData,frame⟩,hw⟩
  dsimp only at hPC hData frame hw
  subst e w
  have callerFrame : ∀ p, owned p → (mapAllocatedData d size af).dmem.get? p=d.dmem.get? p :=
    fun p hp => frame p (callerInclude p hp)
  by_cases hZero : size.toBitVec=0#64
  · have hNext : nextPC=mapAllocInitTarget false pc := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := empty af hZero frame
    have hWorld := runsWith_optional_world cpuStep external stop _ 37
      ⟨mapAllocatedData d size af,mapAllocInitTarget false pc⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorld
    intro final hFinal
    rcases hFinal with ⟨hp,⟨object,hObject⟩,hw⟩
    exact ⟨hp,Or.inl ⟨object,0,hObject.memory_frame callerFrame⟩,hw⟩
  · have hNext : nextPC=pc+21 := by simpa [hZero] using hPC
    clear hPC
    subst nextPC
    have hTail := mapped af hZero frame
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hTail
    intro final hFinal
    rcases hFinal with ⟨hp,hResult,hw⟩
    exact ⟨hp,hResult.memory_frame callerFrame,hw⟩

end Mochi.Machine.Mmap

