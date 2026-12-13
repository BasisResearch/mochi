import MochiMmap.ErrorIOInputs
import MochiMmap.DecodeError

namespace Mochi.Machine.Mmap

/-- The native error representation supplies its live graph's memory footprint,
its frame proof and separation from the next C return-stack word. -/
def ErrorWithFootprint (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop)
    (callSlot : BitVec 64) (mem : DataMem) (value : UInt64) (number : UInt32) (path : UInt64) : Prop :=
  ∃ roots : BitVec 64 → Prop, rep mem value number path ∧
    (∀ newer : DataMem, rep mem value number path →
      (∀ p, roots p → newer.get? p=mem.get? p) → rep newer value number path) ∧
    ∀ p, roots p → ∀ i, i < 8 → p ≠ callSlot+BitVec.ofNat 64 i

/-- The footprint representation retains the original error interpretation. -/
theorem error_footprint_rep (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop)
    (callSlot : BitVec 64) (mem : DataMem) (value : UInt64) (number : UInt32) (path : UInt64)
    (h : ErrorWithFootprint rep callSlot mem value number path) : rep mem value number path := by
  obtain ⟨roots,hRep,hFrame,hSeparate⟩ := h
  exact hRep

/-- Selected ownership grows to retain the decoded error graph through the
actual heartbeat, IO allocation and complete original caller return. -/
theorem error_footprint_io_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d caller : MachineData)
    (stop heartbeatPC : Int64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop)
    (number : UInt32) (path : UInt64)
    (hError : ErrorWithFootprint rep (d.regs.rsp.toBitVec-8#64) d.dmem d.regs.rbx number path)
    (contexts : ∀ roots : BitVec 64 → Prop,
      (∀ p, roots p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) →
      ErrorHeartbeatInputs execute (fun p => owned p ∨ roots p) large fsBase d caller stop heartbeatPC) :
    runsWith execute stop
      (fun final => IOObjectReturn owned d.dmem caller true d.regs.rbx final ∧
        rep final.data.dmem d.regs.rbx number path) 19 ⟨d,heartbeatPC⟩ := by
  obtain ⟨roots,hRep,hStable,hSeparate⟩ := hError
  have hRun := (contexts roots hSeparate).complete execute _ large fsBase d caller stop heartbeatPC
  apply runsWith_post_mono ?_ hRun
  intro final hIO
  exact ⟨hIO.mono (fun p hp => Or.inl hp),
    hStable final.data.dmem hRep (fun p hp => hIO.frame.memory p (Or.inr hp))⟩


/-- A live-footprint error interpretation entails the original decoder ABI. -/
theorem decode_error_footprint_contract
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (callSlot : BitVec 64)
    (number : UInt32) (path : UInt64) (entry : Int64) (runtime : MachineState → Effects)
    (h : DecodeErrorContract owned available live (ErrorWithFootprint rep callSlot)
      number path entry runtime) :
    DecodeErrorContract owned available live rep number path entry runtime := by
  intro d ret word hAvailable hAligned hNumber hPath hWord hReturn
  apply effects_all_mono _ _ _ ?_
    (h d ret word hAvailable hAligned hNumber hPath hWord hReturn)
  intro t ht
  exact ⟨ht.1,⟨ht.2.toByteReturn,
    error_footprint_rep rep callSlot t.data.dmem t.data.regs.rax number path ht.2.decoded,ht.2.live⟩⟩

end Mochi.Machine.Mmap
