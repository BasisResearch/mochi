import MochiMmap.ConstructorFrames
import MochiMmap.OpenSavedStack
import MochiMmap.OpenEpilogue
import MochiMmap.IOResultWords

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The complete error-result suffix stores its error tag and payload,
checks the TLS canary, restores the caller and returns the full IO pointer.
All post-store code and stack loads follow from the proved RAM frame. -/
theorem io_error_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc stop : Int64) (canary oldHead oldPayload : Int)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem pc.toBitVec (ioResultWordsBytes true) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem ((pc+17)).toBitVec (openEpilogueBytes large) →
      execute ⟨e,(pc+17)⟩=stepWith (fetchG fsBase) ⟨e,(pc+17)⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem ((pc+17)+8).toBitVec canaryCheckBytes →
      execute ⟨e,((pc+17)+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((pc+17)+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem ((pc+17)+23).toBitVec (openReturnBytes large) →
      execute ⟨e,((pc+17)+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((pc+17)+23)+.ofNat off⟩)
    (hcWords : BytesAt d.dmem pc.toBitVec (ioResultWordsBytes true))
    (hcEpilogue : BytesAt d.dmem ((pc+17)).toBitVec (openEpilogueBytes large))
    (hWordsOwned : ∀ i, i < 17 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned (((pc+17)).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → pc+.ofNat off ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → (pc+17)+.ofNat off ≠ stop)
    (hHead : Mem.loadInt d.dmem d.regs.rax.toBitVec 8=some oldHead)
    (hPayload : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8=some oldPayload)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary) :
    runsWith execute stop
      (U8Result {caller with dmem := (ioResultWordsData true d).dmem,zmms := d.zmms} d.regs.rax)
      12 ⟨d,pc⟩ := by
  let final := ioResultWordsData true d
  apply io_result_words_loaded execute owned true fsBase d pc stop oldHead oldPayload 9 _
    hwords hcWords hWordsOwned hSeparate hsWords hHead hPayload
  intro hFrame
  have hEpilogueBytes : BytesAt final.dmem ((pc+17)).toBitVec (openEpilogueBytes large) :=
    bytesAt_frame hFrame (by cases large <;> simpa [openEpilogueBytes,canaryCheckBytes,
      canaryLoadBytes,canarySubBytes,openReturnBytes] using hEpilogueOwned) hcEpilogue
  have hStackFinal : OpenReturnStack large final caller stop :=
    OpenReturnStack.frame owned large d final caller stop hStack (by rfl) (by rfl) (by rfl) hFrame (by
      intro offset ho i hi
      have hbound : offset ≤ 32 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hStackOwned (offset+i) (by omega))
  have hTlsFinal : Mem.loadInt final.dmem (fsBase+40#64) 8=some canary :=
    (loadInt_frame _ 8 hFrame hTlsOwned).trans hTls
  have hCanaryFinal : Mem.loadInt final.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary :=
    (loadInt_frame _ 8 hFrame hCanaryOwned).trans hCanary
  exact open_epilogue_loaded execute large fsBase final caller ((pc+17)) stop canary
    (hload final hEpilogueBytes) hcheck hreturn hEpilogueBytes hsEpilogue hStackFinal hTlsFinal hCanaryFinal

end Mochi.Machine.Mmap
