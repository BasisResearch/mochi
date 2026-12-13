import MochiMmap.InitInputs
import MochiMmap.Fragments
import MochiMmap.World

namespace Mochi.Machine.Mmap

/-- The full compiled initializer, including its four linked displacement fields. -/
def initBytes (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8) : List UInt8 :=
  initPrefixBytes ++ [0x48,0x8d,0x35,fa,fb,fc,fd] ++
    [0x48,0x8d,0x3d,za,zb,zc,zd] ++ [0xe8,ca,cb,cc,cd] ++
    [0x48,0x89,0x05,sa,sb,sc,sd] ++ initReturnBytes

theorem init_bytes_length (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8) :
    (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd).length=39 := rfl

/-- One complete loaded code window supplies each existing initializer block. -/
theorem init_bytes_fields (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    {mem : DataMem} (base : Int64)
    (hc : BytesAt mem base.toBitVec (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)) :
    BytesAt mem base.toBitVec initPrefixBytes ∧
    BytesAt mem (base+8).toBitVec [0x48,0x8d,0x35,fa,fb,fc,fd] ∧
    BytesAt mem (base+15).toBitVec [0x48,0x8d,0x3d,za,zb,zc,zd] ∧
    BytesAt mem (base+22).toBitVec [0xe8,ca,cb,cc,cd] ∧
    BytesAt mem (base+27).toBitVec [0x48,0x89,0x05,sa,sb,sc,sd] ∧
    BytesAt mem (base+34).toBitVec initReturnBytes := by
  have part (bytes : List UInt8) (offset : Nat)
      (hpart : bytes=((initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd).drop offset).take bytes.length)
      (hfit : offset+bytes.length ≤ 39) :
      BytesAt mem (base+Int64.ofNat offset).toBitVec bytes := by
    simpa only [Nat.zero_add] using
      bytesAt_fragment_at base 0 offset _ bytes
        (by simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hc)
        hpart.symm (by simpa only [init_bytes_length] using hfit)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      part initPrefixBytes 0 (by rfl)
        (by change 0+8 ≤ 39; decide)
  · simpa only [show (Int64.ofNat 8 : Int64)=8 by rfl] using
      part [0x48,0x8d,0x35,fa,fb,fc,fd] 8 (by rfl)
        (by change 8+7 ≤ 39; decide)
  · simpa only [show (Int64.ofNat 15 : Int64)=15 by rfl] using
      part [0x48,0x8d,0x3d,za,zb,zc,zd] 15 (by rfl)
        (by change 15+7 ≤ 39; decide)
  · simpa only [show (Int64.ofNat 22 : Int64)=22 by rfl] using
      part [0xe8,ca,cb,cc,cd] 22 (by rfl)
        (by change 22+5 ≤ 39; decide)
  · simpa only [show (Int64.ofNat 27 : Int64)=27 by rfl] using
      part [0x48,0x89,0x05,sa,sb,sc,sd] 27 (by rfl)
        (by change 27+7 ≤ 39; decide)
  · simpa only [show (Int64.ofNat 34 : Int64)=34 by rfl] using
      part initReturnBytes 34 (by rfl)
        (by change 34+5 ≤ 39; decide)

/-- The complete loaded initializer window executes under its physical inputs. -/
theorem InitInputs.complete_bytes
    (execute : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (inputs : InitInputs execute callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hc : BytesAt d.dmem base.toBitVec (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd))
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (htCall : entry = base+27+rel32Offset ca cb cc cd)
    (htSlot : slot = base+34+rel32Offset sa sb sc sd) :
    runsWith execute stop
      (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax = classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64)
      9 ⟨d,base⟩ := by
  obtain ⟨hcPrefix,hcForeach,hcFinalizer,hcCall,hcStore,hcReturn⟩ :=
    init_bytes_fields fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd base hc
  exact inputs.complete execute callerOwned preserved preResources available runtime d
    base foreachEntry finalizerEntry entry slot stop fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd
    hcPrefix hcForeach hcFinalizer hcCall hcStore hcReturn htForeach htFinalizer htCall htSlot

/-- The complete initializer callback retains the external state under the
same checked C code and supplied standard registration ABI. -/
theorem InitInputs.world_bytes
    {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (inputs : InitInputs (optionalCpuEngine cpuStep) callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hc : BytesAt d.dmem base.toBitVec (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd))
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (htCall : entry = base+27+rel32Offset ca cb cc cd)
    (htSlot : slot = base+34+rel32Offset sa sb sc sd) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=stop ∧
        (∃ classPointer : UInt64,
          ByteReturn callerOwned d classPointer.toUInt8 t.cpu ∧ t.cpu.data.regs.rax=classPointer ∧
          Mem.loadInt t.cpu.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
          ExternalClassMemory t.cpu.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) ∧
        t.world=world) ⟨⟨d,base⟩,world⟩ := by
  exact runsWith_optional_world cpuStep external stop
    (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax = classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64) 9 ⟨d,base⟩ world
    (inputs.complete_bytes (optionalCpuEngine cpuStep) callerOwned preserved preResources
      available runtime d base foreachEntry finalizerEntry entry slot stop
      fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd hc htForeach htFinalizer htCall htSlot)

end Mochi.Machine.Mmap
