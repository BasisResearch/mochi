import MochiMmap.CloseIOSuccess
import MochiMmap.HeaderCopyAll

namespace Mochi.Machine.Mmap

/-- Physical byte/code resources for every emitted header-copy branch. -/
structure HeaderCopyInputs
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (large : Bool)
    (fsBase : BitVec 64)
    (d : MachineData)
    (pc stop : Int64)
    (byte : Nat → UInt8) where
  hcodeDispatch : ∀ e : MachineData, ∀ off : Nat, off < 29 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  hcodeQwords : ∀ e : MachineData, ∀ off : Nat, off < 57 →
      execute ⟨e,mapHeaderDispatchTarget large pc+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderDispatchTarget large pc+.ofNat off⟩
  hcodeDwords : ∀ e : MachineData, ∀ off : Nat, off < 24 →
      execute ⟨e,mapHeaderFourTarget large (pc+10)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderFourTarget large (pc+10)+.ofNat off⟩
  hcodeTiny : ∀ e : MachineData, ∀ off : Nat, off < 37 →
      execute ⟨e,mapHeaderNonzeroTarget large (pc+20)+.ofNat off⟩=
        stepWith (fetchH fsBase) ⟨e,mapHeaderNonzeroTarget large (pc+20)+.ofNat off⟩
  hc : HeaderCopyCode large d.dmem pc
  hQwordsOwned : ∀ i, i < 57 → owned ((mapHeaderDispatchTarget large pc).toBitVec+BitVec.ofNat 64 i)
  hDwordsOwned : ∀ i, i < 24 → owned ((mapHeaderFourTarget large (pc+10)).toBitVec+BitVec.ofNat 64 i)
  hTinyOwned : ∀ i, i < 37 → owned ((mapHeaderNonzeroTarget large (pc+20)).toBitVec+BitVec.ofNat 64 i)
  hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i)
  hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i
  hsDispatch : ∀ off : Nat, off < 29 → pc+.ofNat off ≠ stop
  hsQwords : ∀ off : Nat, off < 57 → mapHeaderDispatchTarget large pc+.ofNat off ≠ stop
  hsDwords : ∀ off : Nat, off < 24 → mapHeaderFourTarget large (pc+10)+.ofNat off ≠ stop
  hsTiny : ∀ off : Nat, off < 37 → mapHeaderNonzeroTarget large (pc+20)+.ofNat off ≠ stop
  hlo : 1 ≤ d.regs.r12.toNat
  hhi : d.regs.r12.toNat ≤ 16
  hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int)
  hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word

/-- Existing exact header-copy paths share the supplied physical resources. -/
theorem HeaderCopyInputs.continue
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (large : Bool)
    (fsBase : BitVec 64)
    (d : MachineData)
    (pc stop : Int64)
    (byte : Nat → UInt8)
    (inputs : HeaderCopyInputs execute owned large fsBase d pc stop byte)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ e : MachineData, HeaderCopyResult owned d byte e →
      runsWith execute stop post fuel ⟨e,headerCopyClose large pc⟩) :
    runsWith execute stop post (fuel+21) ⟨d,pc⟩ := by
  exact header_copy_all_loaded execute owned large fsBase d pc stop byte fuel post
    inputs.hcodeDispatch inputs.hcodeQwords inputs.hcodeDwords inputs.hcodeTiny
    inputs.hc inputs.hQwordsOwned inputs.hDwordsOwned inputs.hTinyOwned
    inputs.hSourceOwned inputs.hseparate inputs.hsDispatch inputs.hsQwords
    inputs.hsDwords inputs.hsTiny inputs.hlo inputs.hhi
    inputs.hread inputs.hstorage
    cont

/-- Header stores grow the native mapping footprint before descriptor close. -/
structure HeaderVexInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64) where
  copy : HeaderCopyInputs execute owned false fsBase d pc stop byte
  contexts : ∀ e, HeaderCopyResult owned d byte e →
    CloseVexInputs execute
      (fun p => owned p ∨ ∃ i, i < 16 ∧ p=d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size (fun i => byte i.toNat)
      (headerCopyClose false pc) stop

/-- Every positive header-copy case continues through the complete successful
close/allocation path and retains the original caller frame. -/
theorem HeaderVexInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64)
    (inputs : HeaderVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13
        mapped size (fun i => byte i.toNat) final)
      58 ⟨d,pc⟩ := by
  apply inputs.copy.continue execute owned false fsBase d pc stop byte 37 _
  intro e hCopy
  have hTail := (inputs.contexts e hCopy).complete execute _ fsBase e caller
    classPointer mapped size (fun i => byte i.toNat) (headerCopyClose false pc) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hSmall : MappedIOObjectReturn owned e.dmem caller object classPointer e.regs.r13
      mapped size (fun i => byte i.toNat) final := hObject.mono (fun p hp => Or.inl hp)
  have hr13 : e.regs.r13=d.regs.r13 := hCopy.map
  exact ⟨object,by simpa only [hr13] using hSmall.memory_frame hCopy.memory⟩

/-- Header stores grow the native mapping footprint before descriptor close. -/
structure HeaderLegacyInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64) where
  copy : HeaderCopyInputs execute owned true fsBase d pc stop byte
  contexts : ∀ e, HeaderCopyResult owned d byte e →
    CloseLegacyInputs execute
      (fun p => owned p ∨ ∃ i, i < 16 ∧ p=d.regs.r13.toBitVec+16#64+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size (fun i => byte i.toNat)
      (headerCopyClose true pc) stop

/-- Every positive header-copy case continues through the complete successful
close/allocation path and retains the original caller frame. -/
theorem HeaderLegacyInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc stop : Int64)
    (inputs : HeaderLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13
        mapped size (fun i => byte i.toNat) final)
      60 ⟨d,pc⟩ := by
  apply inputs.copy.continue execute owned true fsBase d pc stop byte 39 _
  intro e hCopy
  have hTail := (inputs.contexts e hCopy).complete execute _ fsBase e caller
    classPointer mapped size (fun i => byte i.toNat) (headerCopyClose true pc) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hSmall : MappedIOObjectReturn owned e.dmem caller object classPointer e.regs.r13
      mapped size (fun i => byte i.toNat) final := hObject.mono (fun p hp => Or.inl hp)
  have hr13 : e.regs.r13=d.regs.r13 := hCopy.map
  exact ⟨object,by simpa only [hr13] using hSmall.memory_frame hCopy.memory⟩



end Mochi.Machine.Mmap
