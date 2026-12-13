import MochiMmap.InitAll

namespace Mochi.Machine.Mmap


/-- Existing code/runtime equations and physical caller resources for the
complete initializer. The callback body follows from the checked C instructions. -/
structure InitInputs
    (execute : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop)
    (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64) where
  oldCall : Int
  oldSlot : Int
  word : Int
  hcode : ∀ e : MachineData, ∀ off : Nat, off < 39 →
      execute ⟨e,base+.ofNat off⟩ = stepWith fetchF ⟨e,base+.ofNat off⟩
  hruntime : ∀ e : MachineData, execute ⟨e,entry⟩ = runtime ⟨e,entry⟩
  hs : ∀ off : Nat, off < 39 → base+.ofNat off ≠ stop
  hsEntry : entry ≠ stop
  hcaller : ∀ p, callerOwned p → preserved p
  hresources : ∀ p, (preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j) → preResources p
  hcallSeparate : ∀ p, preResources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-16).toBitVec+BitVec.ofNat 64 j
  hslotSeparate : ∀ p, preserved p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j
  hstoreOwned : ∀ j, j < 7 → preserved ((base+27).toBitVec+BitVec.ofNat 64 j)
  hreturnOwned : ∀ j, j < initReturnBytes.length → preserved ((base+34).toBitVec+BitVec.ofNat 64 j)
  hwordOwned : ∀ j, j < 8 → preserved (d.regs.rsp.toBitVec+BitVec.ofNat 64 j)
  hcallWord : Mem.loadInt d.dmem (d.regs.rsp-16).toBitVec 8 = some oldCall
  hslotWord : Mem.loadInt d.dmem slot.toBitVec 8 = some oldSlot
  hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word
  hreturn : BitVec.ofInt 64 word = stop.toBitVec
  halign : d.regs.rsp.toNat % 16 = 8
  havailable : ∀ e : MachineData,
      (∀ p, preResources p → e.dmem.get? p = d.dmem.get? p) →
      e.regs.rsp = d.regs.rsp-16 → e.regs.rdi = finalizerEntry.toUInt64 →
      e.regs.rsi = foreachEntry.toUInt64 → available e
  hcontract : RegisterClassContract
      (fun p => preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j)
      available entry runtime

/-- The retained resources instantiate the existing nine-step initializer. -/
theorem InitInputs.complete
    (execute : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop)
    (available : MachineData → Prop)
    (runtime : MachineState → Effects)
    (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (inputs : InitInputs execute callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hcPrefix : BytesAt d.dmem base.toBitVec initPrefixBytes)
    (hcForeach : BytesAt d.dmem (base+8).toBitVec [0x48,0x8d,0x35,fa,fb,fc,fd])
    (hcFinalizer : BytesAt d.dmem (base+15).toBitVec [0x48,0x8d,0x3d,za,zb,zc,zd])
    (hcCall : BytesAt d.dmem (base+22).toBitVec [0xe8,ca,cb,cc,cd])
    (hcStore : BytesAt d.dmem (base+27).toBitVec [0x48,0x89,0x05,sa,sb,sc,sd])
    (hcReturn : BytesAt d.dmem (base+34).toBitVec initReturnBytes)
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
  exact init_all_loaded execute callerOwned preserved preResources available runtime d
    base foreachEntry finalizerEntry entry slot stop
    fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd inputs.oldCall inputs.oldSlot inputs.word
    inputs.hcode inputs.hruntime hcPrefix hcForeach hcFinalizer
    hcCall hcStore hcReturn htForeach htFinalizer
    htCall htSlot inputs.hs inputs.hsEntry inputs.hcaller
    inputs.hresources inputs.hcallSeparate inputs.hslotSeparate inputs.hstoreOwned inputs.hreturnOwned
    inputs.hwordOwned inputs.hcallWord inputs.hslotWord inputs.hword inputs.hreturn
    inputs.halign inputs.havailable inputs.hcontract


end Mochi.Machine.Mmap
