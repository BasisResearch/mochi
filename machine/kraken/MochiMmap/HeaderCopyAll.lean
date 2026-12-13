import MochiMmap.HeaderCopyWords
import MochiMmap.HeaderDispatchAll

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure HeaderCopyCode (large : Bool) (mem : DataMem) (pc : Int64) : Prop where
  dispatch : BytesAt mem pc.toBitVec (headerDispatchBytes large)
  qwords : BytesAt mem (mapHeaderDispatchTarget large pc).toBitVec (mapHeaderBulkBytes large)
  dwords : BytesAt mem (mapHeaderFourTarget large (pc+10)).toBitVec (mapHeaderSmallBytes large)
  tiny : BytesAt mem (mapHeaderNonzeroTarget large (pc+20)).toBitVec (mapHeaderTinyBytes large)

def headerCopyClose (large : Bool) (pc : Int64) : Int64 :=
  pc+.ofNat (if large then 37 else 39)

theorem header_copy_targets (large : Bool) (pc : Int64) :
    mapHeaderBulkTarget large (mapHeaderDispatchTarget large pc)=headerCopyClose large pc ∧
    mapHeaderSmallTarget large (mapHeaderFourTarget large (pc+10))=headerCopyClose large pc ∧
    mapHeaderTinyTarget large (mapHeaderNonzeroTarget large (pc+20))=headerCopyClose large pc := by
  cases large <;> simp only [mapHeaderBulkTarget,mapHeaderDispatchTarget,mapHeaderSmallTarget,
    mapHeaderFourTarget,mapHeaderTinyTarget,mapHeaderNonzeroTarget,headerCopyClose,
    Bool.false_eq_true,↓reduceIte,Int64.sub_eq_add_neg,Int64.add_assoc,
    show (Int64.ofNat 279+ -Int64.ofNat 240)=Int64.ofNat 39 by decide,
    show (Int64.ofNat 285+ -Int64.ofNat 248)=Int64.ofNat 37 by decide,
    show (10+(Int64.ofNat 397+ -Int64.ofNat 368) : Int64)=Int64.ofNat 39 by decide,
    show (10+(Int64.ofNat 403+ -Int64.ofNat 376) : Int64)=Int64.ofNat 37 by decide,
    show (20+(Int64.ofNat 316+ -Int64.ofNat 297) : Int64)=Int64.ofNat 39 by decide,
    show (20+(Int64.ofNat 322+ -Int64.ofNat 305) : Int64)=Int64.ofNat 37 by decide,
    and_self]

/-- Header-copy resources depend on the registers and RAM retained by the
selector, so its updated flags do not alter the original input contract. -/
theorem HeaderCopyResult.of_status {owned : BitVec 64 → Prop} {before after : MachineData}
    {byte : Nat → UInt8} {status : StatusFlags}
    (h : HeaderCopyResult owned {before with status := status} byte after) :
    HeaderCopyResult owned before byte after :=
  ⟨h.stack,h.descriptor,h.path,h.map,h.r14,h.r15,h.vectors,h.memory,h.bytes⟩

/-- All fetched dispatch and copy paths save precisely the represented file
header and reach close. The uniform bound includes every branch and overlap. -/
theorem header_copy_all_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (byte : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcodeDispatch : ∀ e : MachineData, ∀ off : Nat, off < 29 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeQwords : ∀ e : MachineData, ∀ off : Nat, off < 57 →
      execute ⟨e,mapHeaderDispatchTarget large pc+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderDispatchTarget large pc+.ofNat off⟩)
    (hcodeDwords : ∀ e : MachineData, ∀ off : Nat, off < 24 →
      execute ⟨e,mapHeaderFourTarget large (pc+10)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderFourTarget large (pc+10)+.ofNat off⟩)
    (hcodeTiny : ∀ e : MachineData, ∀ off : Nat, off < 37 →
      execute ⟨e,mapHeaderNonzeroTarget large (pc+20)+.ofNat off⟩=
        stepWith (fetchH fsBase) ⟨e,mapHeaderNonzeroTarget large (pc+20)+.ofNat off⟩)
    (hc : HeaderCopyCode large d.dmem pc)
    (hQwordsOwned : ∀ i, i < 57 → owned ((mapHeaderDispatchTarget large pc).toBitVec+BitVec.ofNat 64 i))
    (hDwordsOwned : ∀ i, i < 24 → owned ((mapHeaderFourTarget large (pc+10)).toBitVec+BitVec.ofNat 64 i))
    (hTinyOwned : ∀ i, i < 37 → owned ((mapHeaderNonzeroTarget large (pc+20)).toBitVec+BitVec.ofNat 64 i))
    (hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hsDispatch : ∀ off : Nat, off < 29 → pc+.ofNat off ≠ stop)
    (hsQwords : ∀ off : Nat, off < 57 → mapHeaderDispatchTarget large pc+.ofNat off ≠ stop)
    (hsDwords : ∀ off : Nat, off < 24 → mapHeaderFourTarget large (pc+10)+.ofNat off ≠ stop)
    (hsTiny : ∀ off : Nat, off < 37 → mapHeaderNonzeroTarget large (pc+20)+.ofNat off ≠ stop)
    (hlo : 1 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 16)
    (hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int))
    (hstorage : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt d.dmem ((d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word)
    (cont : ∀ e : MachineData, HeaderCopyResult owned d byte e →
      runsWith execute stop post fuel ⟨e,headerCopyClose large pc⟩) :
    runsWith execute stop post (fuel+21) ⟨d,pc⟩ := by
  rcases header_copy_targets large pc with ⟨hCloseQ,hCloseD,hCloseT⟩
  refine header_dispatch_all_loaded execute large fsBase d pc stop (fuel+15) post
    hcodeDispatch hc.dispatch hsDispatch hlo hhi ?_
  intro status
  by_cases h8 : d.regs.r12.toNat < 8
  · by_cases h4 : d.regs.r12.toNat < 4
    · simp only [headerCopyEntry,h8,h4,↓reduceIte]
      apply runsWith_fuel_mono (n := fuel+8) (by omega)
      refine header_tiny_copy_loaded execute owned large fsBase {d with status := status}
        (mapHeaderNonzeroTarget large (pc+20)) stop byte fuel post hcodeTiny hc.tiny hTinyOwned
        hSourceOwned hseparate hsTiny hlo (show d.regs.r12.toNat ≤ 3 by omega) hread hstorage ?_
      intro e hresult
      rw [hCloseT]
      exact cont e hresult.of_status
    · simp only [headerCopyEntry,h8,h4,↓reduceIte]
      apply runsWith_fuel_mono (n := fuel+6) (by omega)
      refine header_dwords_copy_loaded execute owned large fsBase {d with status := status}
        (mapHeaderFourTarget large (pc+10)) stop byte fuel post hcodeDwords hc.dwords hDwordsOwned
        hSourceOwned hseparate hsDwords (show 4 ≤ d.regs.r12.toNat by omega) (show d.regs.r12.toNat ≤ 7 by omega) hread hstorage ?_
      intro e hresult
      rw [hCloseD]
      exact cont e hresult.of_status
  · simp only [headerCopyEntry,h8,↓reduceIte]
    refine header_qwords_copy_loaded execute owned large fsBase {d with status := status}
      (mapHeaderDispatchTarget large pc) stop byte fuel post hcodeQwords hc.qwords hQwordsOwned
      hSourceOwned hseparate hsQwords (show 8 ≤ d.regs.r12.toNat by omega) hhi hread hstorage ?_
    intro e hresult
    rw [hCloseQ]
    exact cont e hresult.of_status

end Mochi.Machine.Mmap
