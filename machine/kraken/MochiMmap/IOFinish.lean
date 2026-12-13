import MochiMmap.ConstructorFrames
import MochiMmap.OpenSavedStack
import MochiMmap.OpenEpilogue
import MochiMmap.IOResultWords

namespace Mochi.Machine.Mmap

open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def ioSuccessJumpBytes (large : Bool) : List UInt8 := [0xeb,if large then 0x4b else 0x4d]

def ioSuccessJumpTarget (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 77 else 79)

def ioSuccessEpiloguePC (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 94 else 96)

theorem io_success_jump_fetch (large : Bool) (fsBase : BitVec 64)
    {mem : DataMem} (pc : Int64) (hc : BytesAt mem pc.toBitVec (ioSuccessJumpBytes large)) :
    fetchG fsBase mem pc=some ⟨2,.branch none (ioSuccessJumpTarget large pc)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by simp [ioSuccessJumpBytes])
    (d := ⟨2,.branch none ((pc+.ofNat 0)+2+.ofNat (if large then 75 else 77))⟩)
    (by cases large <;> rfl)
  cases large <;> simpa only [fetchG,ioSuccessJumpTarget,Bool.false_eq_true,↓reduceIte,
    show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero,Int64.add_assoc,
    show (2+Int64.ofNat 75 : Int64)=Int64.ofNat 77 by decide,
    show (2+Int64.ofNat 77 : Int64)=Int64.ofNat 79 by decide] using h

theorem io_success_jump_loaded (execute : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (ioSuccessJumpBytes large)) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨d,ioSuccessJumpTarget large pc⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (io_success_jump_fetch large fsBase pc hc) ?_
  simpa [instruction,Effects.All] using cont

theorem io_success_jump_epilogue (large : Bool) (pc : Int64) :
    ioSuccessJumpTarget large (pc+17)=ioSuccessEpiloguePC large pc := by
  cases large <;> simp only [ioSuccessJumpTarget,ioSuccessEpiloguePC,Bool.false_eq_true,↓reduceIte,
    Int64.add_assoc,show (17+Int64.ofNat 77 : Int64)=Int64.ofNat 94 by decide,
    show (17+Int64.ofNat 79 : Int64)=Int64.ofNat 96 by decide]

/-- The complete success-result suffix stores both object words, takes its
actual jump, checks the TLS canary, restores the caller and returns the full
IO pointer. All code, canary and saved-stack reads follow from its RAM frame. -/
theorem io_success_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (pc stop : Int64) (canary oldHead oldPayload : Int)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem pc.toBitVec (ioResultWordsBytes false) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hjump : ∀ e : MachineData, BytesAt e.dmem (pc+17).toBitVec (ioSuccessJumpBytes large) →
      execute ⟨e,pc+17⟩=stepWith (fetchG fsBase) ⟨e,pc+17⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem (ioSuccessEpiloguePC large pc).toBitVec (openEpilogueBytes large) →
      execute ⟨e,ioSuccessEpiloguePC large pc⟩=stepWith (fetchG fsBase) ⟨e,ioSuccessEpiloguePC large pc⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem (ioSuccessEpiloguePC large pc+8).toBitVec canaryCheckBytes →
      execute ⟨e,(ioSuccessEpiloguePC large pc+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(ioSuccessEpiloguePC large pc+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem (ioSuccessEpiloguePC large pc+23).toBitVec (openReturnBytes large) →
      execute ⟨e,(ioSuccessEpiloguePC large pc+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(ioSuccessEpiloguePC large pc+23)+.ofNat off⟩)
    (hcWords : BytesAt d.dmem pc.toBitVec (ioResultWordsBytes false))
    (hcJump : BytesAt d.dmem (pc+17).toBitVec (ioSuccessJumpBytes large))
    (hcEpilogue : BytesAt d.dmem (ioSuccessEpiloguePC large pc).toBitVec (openEpilogueBytes large))
    (hWordsOwned : ∀ i, i < 17 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hJumpOwned : ∀ i, i < 2 → owned ((pc+17).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned ((ioSuccessEpiloguePC large pc).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 i)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → pc+.ofNat off ≠ stop)
    (hsJump : pc+17 ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → ioSuccessEpiloguePC large pc+.ofNat off ≠ stop)
    (hHead : Mem.loadInt d.dmem d.regs.rax.toBitVec 8=some oldHead)
    (hPayload : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 8=some oldPayload)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary) :
    runsWith execute stop
      (U8Result {caller with dmem := (ioResultWordsData false d).dmem,zmms := d.zmms} d.regs.rax)
      13 ⟨d,pc⟩ := by
  let final := ioResultWordsData false d
  apply io_result_words_loaded execute owned false fsBase d pc stop oldHead oldPayload 10 _
    hwords hcWords hWordsOwned hSeparate hsWords hHead hPayload
  intro hFrame
  have hJumpBytes : BytesAt final.dmem (pc+17).toBitVec (ioSuccessJumpBytes large) :=
    bytesAt_frame hFrame (by simpa [ioSuccessJumpBytes] using hJumpOwned) hcJump
  have hEpilogueBytes : BytesAt final.dmem (ioSuccessEpiloguePC large pc).toBitVec (openEpilogueBytes large) :=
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
  apply io_success_jump_loaded execute large fsBase final (pc+17) stop 9 _
    (hjump final hJumpBytes) hJumpBytes hsJump
  rw [io_success_jump_epilogue]
  exact open_epilogue_loaded execute large fsBase final caller (ioSuccessEpiloguePC large pc) stop canary
    (hload final hEpilogueBytes) hcheck hreturn hEpilogueBytes hsEpilogue hStackFinal hTlsFinal hCanaryFinal

end Mochi.Machine.Mmap
