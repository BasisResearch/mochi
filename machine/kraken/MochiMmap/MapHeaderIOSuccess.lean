import MochiMmap.HeaderIOSuccess
import MochiMmap.MapHeaderPrepare

namespace Mochi.Machine.Mmap

/-- The pointer store grows native ownership before the copied-header suffix. -/
structure HeaderPrepareVexInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64) where
  oldWord : Int
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,9,12] →
    BytesAt e.dmem pc.toBitVec mapHeaderPrepareBytes →
    execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec mapHeaderPrepareBytes
  codeOwned : ∀ i, i < 16 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.r13.toBitVec+BitVec.ofNat 64 i
  distinct : ∀ off : Nat, off ∈ [0,5,9,12] → pc+.ofNat off ≠ stop
  slot : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some oldWord
  contexts : ∀ e : MachineData,
    e.regs={d.regs with rdx := 16,r12 := minWord d.regs.r12 16} →
    e.dmem=Mem.storeInt d.dmem d.regs.r13.toBitVec 8 d.regs.rax.toBitVec.toInt →
    e.zmms=d.zmms →
    (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) →
    Mem.loadInt e.dmem d.regs.r13.toBitVec 8=some (d.regs.rax.toNat : Int) →
    HeaderVexInputs execute
      (fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.r13.toBitVec+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size byte (pc+16) stop

/-- Installing the mapping pointer and bounded header count continues through
the exact header copy and complete successful original caller return. -/
theorem HeaderPrepareVexInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64)
    (inputs : HeaderPrepareVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13
        mapped size (fun i => byte i.toNat) final)
      62 ⟨d,pc⟩ := by
  apply map_header_prepare_loaded execute owned fsBase d pc stop inputs.oldWord 58 _
    inputs.code inputs.bytes inputs.codeOwned inputs.separate inputs.distinct inputs.slot
  intro e hregs hmem hvec hFrame hPointer
  have hTail := (inputs.contexts e hregs hmem hvec hFrame hPointer).complete execute _
    fsBase e caller classPointer mapped size byte (pc+16) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hSmall : MappedIOObjectReturn owned e.dmem caller object classPointer e.regs.r13
      mapped size (fun i => byte i.toNat) final := hObject.mono (fun p hp => Or.inl hp)
  have hr13 : e.regs.r13=d.regs.r13 := by rw [hregs]
  exact ⟨object,by simpa only [hr13] using hSmall.memory_frame hFrame⟩

/-- The pointer store grows native ownership before the copied-header suffix. -/
structure HeaderPrepareLegacyInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64) where
  oldWord : Int
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,5,9,12] →
    BytesAt e.dmem pc.toBitVec mapHeaderPrepareBytes →
    execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec mapHeaderPrepareBytes
  codeOwned : ∀ i, i < 16 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.r13.toBitVec+BitVec.ofNat 64 i
  distinct : ∀ off : Nat, off ∈ [0,5,9,12] → pc+.ofNat off ≠ stop
  slot : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some oldWord
  contexts : ∀ e : MachineData,
    e.regs={d.regs with rdx := 16,r12 := minWord d.regs.r12 16} →
    e.dmem=Mem.storeInt d.dmem d.regs.r13.toBitVec 8 d.regs.rax.toBitVec.toInt →
    e.zmms=d.zmms →
    (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) →
    Mem.loadInt e.dmem d.regs.r13.toBitVec 8=some (d.regs.rax.toNat : Int) →
    HeaderLegacyInputs execute
      (fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.r13.toBitVec+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size byte (pc+16) stop

/-- Installing the mapping pointer and bounded header count continues through
the exact header copy and complete successful original caller return. -/
theorem HeaderPrepareLegacyInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64)
    (inputs : HeaderPrepareLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13
        mapped size (fun i => byte i.toNat) final)
      64 ⟨d,pc⟩ := by
  apply map_header_prepare_loaded execute owned fsBase d pc stop inputs.oldWord 60 _
    inputs.code inputs.bytes inputs.codeOwned inputs.separate inputs.distinct inputs.slot
  intro e hregs hmem hvec hFrame hPointer
  have hTail := (inputs.contexts e hregs hmem hvec hFrame hPointer).complete execute _
    fsBase e caller classPointer mapped size byte (pc+16) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hSmall : MappedIOObjectReturn owned e.dmem caller object classPointer e.regs.r13
      mapped size (fun i => byte i.toNat) final := hObject.mono (fun p hp => Or.inl hp)
  have hr13 : e.regs.r13=d.regs.r13 := by rw [hregs]
  exact ⟨object,by simpa only [hr13] using hSmall.memory_frame hFrame⟩

end Mochi.Machine.Mmap
