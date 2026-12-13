import MochiMmap.InitBytes

namespace Mochi.Machine.Mmap


/-- Native once dispatch and resumption surround the actual compiled callback.
The supplied native glue contains no initializer execution premise. -/
theorem init_once_world
    {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (ready : MachineData → Prop)
    (inputs : ∀ d, ready d → InitInputs (optionalCpuEngine cpuStep)
      callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (hCode : ∀ d, ready d → BytesAt d.dmem base.toBitVec
      (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd))
    (htForeach : foreachEntry=base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry=base+22+rel32Offset za zb zc zd)
    (htCall : entry=base+27+rel32Offset ca cb cc cd)
    (htSlot : slot=base+34+rel32Offset sa sb sc sd)
    (before : WorldState World) (post : WorldState World → Prop)
    (hDispatch : Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=base ∧ ready t.cpu.data ∧ t.world=world) before)
    (hResume : ∀ d, ready d → ∀ t : WorldState World,
      t.cpu.pc=stop →
      (∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t.cpu ∧ t.cpu.data.regs.rax=classPointer ∧
        Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
        ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) →
      t.world=world → Eventually (worldWithCpu cpuStep external) post t) :
    Eventually (worldWithCpu cpuStep external) post before := by
  refine eventually_trans (worldWithCpu cpuStep external) _ _ before hDispatch ?_
  intro s hs
  rcases s with ⟨⟨d,pc⟩,w⟩
  rcases hs with ⟨hpc,hready,hworld⟩
  dsimp only at hpc hready hworld
  subst pc
  subst w
  have hInit := (inputs d hready).world_bytes cpuStep external world
    callerOwned preserved preResources available runtime d
    base foreachEntry finalizerEntry entry slot stop
    fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd
    (hCode d hready) htForeach htFinalizer htCall htSlot
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hInit ?_
  intro t ht
  exact hResume d hready t ht.1 ht.2.1 ht.2.2

/-- The real fetched near CALL reaches the supplied library entry with its
complete return word and external state retained. -/
theorem near_call_world
    {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (d : MachineData) (world : World) (pc entry : Int64)
    (a b c z : UInt8) (oldCall : Int)
    (hcode : optionalCpuEngine cpuStep ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hs : pc ≠ entry)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=entry ∧ t.cpu.data=nearCallData d (pc+5) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external entry
    (fun t => t.data=nearCallData d (pc+5)) 1 ⟨d,pc⟩ world
  apply near_call_continue (optionalCpuEngine cpuStep) d pc entry entry a b c z oldCall 0
    (fun t => t.data=nearCallData d (pc+5)) hcode hc ht hs hslot
  simp only [runsWith,↓reduceIte]

/-- The actual constructor CALL surrounds the complete compiled initializer
with the supplied native once dispatch and resumption protocol. -/
theorem init_once_call_world
    {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (ready : MachineData → Prop)
    (inputs : ∀ d, ready d → InitInputs (optionalCpuEngine cpuStep)
      callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (hCode : ∀ d, ready d → BytesAt d.dmem base.toBitVec
      (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd))
    (htForeach : foreachEntry=base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry=base+22+rel32Offset za zb zc zd)
    (htCall : entry=base+27+rel32Offset ca cb cc cd)
    (htSlot : slot=base+34+rel32Offset sa sb sc sd)
    (d : MachineData) (callPC onceEntry : Int64) (oa ob oc oz : UInt8) (oldCall : Int)
    (post : WorldState World → Prop)
    (hcallCode : optionalCpuEngine cpuStep ⟨d,callPC⟩=stepWith fetchF ⟨d,callPC⟩)
    (hcallBytes : BytesAt d.dmem callPC.toBitVec [0xe8,oa,ob,oc,oz])
    (hcallTarget : onceEntry=callPC+5+rel32Offset oa ob oc oz)
    (hcallDistinct : callPC ≠ onceEntry)
    (hcallSlot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (hDispatch : Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=base ∧ ready t.cpu.data ∧ t.world=world) ⟨⟨nearCallData d (callPC+5),onceEntry⟩,world⟩)
    (hResume : ∀ d, ready d → ∀ t : WorldState World,
      t.cpu.pc=stop →
      (∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t.cpu ∧ t.cpu.data.regs.rax=classPointer ∧
        Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
        ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) →
      t.world=world → Eventually (worldWithCpu cpuStep external) post t) :
    Eventually (worldWithCpu cpuStep external) post ⟨⟨d,callPC⟩,world⟩ := by
  have hCall := near_call_world cpuStep external d world callPC onceEntry oa ob oc oz oldCall
    hcallCode hcallBytes hcallTarget hcallDistinct hcallSlot
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  have heq : s=⟨⟨nearCallData d (callPC+5),onceEntry⟩,world⟩ := by
    rcases s with ⟨⟨data,pc⟩,w⟩
    rcases hs with ⟨hpc,hdata,hworld⟩
    dsimp only at hpc hdata hworld
    subst pc
    subst data
    subst w
    rfl
  subst s
  exact init_once_world cpuStep external world callerOwned preserved preResources available
    runtime base foreachEntry finalizerEntry entry slot stop
    fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd ready inputs hCode
    htForeach htFinalizer htCall htSlot _ post hDispatch hResume

end Mochi.Machine.Mmap
