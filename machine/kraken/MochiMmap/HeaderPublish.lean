import MochiMmap.HeaderPublishMemory

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Pointer publication, count clamping and every header-copy path compose
into the concrete pointer/size/saved-byte representation in twenty-five steps. -/
theorem header_publish_copy_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (byte : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcodePrepare : ∀ e : MachineData, ∀ off : Nat, off < 16 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeDispatch : ∀ e : MachineData, ∀ off : Nat, off < 29 →
      execute ⟨e,(pc+16)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+16)+.ofNat off⟩)
    (hcodeQwords : ∀ e : MachineData, ∀ off : Nat, off < 57 →
      execute ⟨e,mapHeaderDispatchTarget large (pc+16)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderDispatchTarget large (pc+16)+.ofNat off⟩)
    (hcodeDwords : ∀ e : MachineData, ∀ off : Nat, off < 24 →
      execute ⟨e,mapHeaderFourTarget large ((pc+16)+10)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,mapHeaderFourTarget large ((pc+16)+10)+.ofNat off⟩)
    (hcodeTiny : ∀ e : MachineData, ∀ off : Nat, off < 37 →
      execute ⟨e,mapHeaderNonzeroTarget large ((pc+16)+20)+.ofNat off⟩=
        stepWith (fetchH fsBase) ⟨e,mapHeaderNonzeroTarget large ((pc+16)+20)+.ofNat off⟩)
    (hcPrepare : BytesAt d.dmem pc.toBitVec mapHeaderPrepareBytes)
    (hcCopy : HeaderCopyCode large d.dmem (pc+16))
    (hPrepareOwned : ∀ i, i < 16 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hDispatchOwned : ∀ i, i < 29 → owned ((pc+16).toBitVec+BitVec.ofNat 64 i))
    (hQwordsOwned : ∀ i, i < 57 → owned ((mapHeaderDispatchTarget large (pc+16)).toBitVec+BitVec.ofNat 64 i))
    (hDwordsOwned : ∀ i, i < 24 → owned ((mapHeaderFourTarget large ((pc+16)+10)).toBitVec+BitVec.ofNat 64 i))
    (hTinyOwned : ∀ i, i < 37 → owned ((mapHeaderNonzeroTarget large ((pc+16)+20)).toBitVec+BitVec.ofNat 64 i))
    (hSourceOwned : ∀ i, i < d.regs.r12.toNat → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hPointerSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.r13.toBitVec+BitVec.ofNat 64 i)
    (hHeaderSeparate : ∀ p, owned p → ∀ i, i < 16 → p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hsPrepare : ∀ off : Nat, off < 16 → pc+.ofNat off ≠ stop)
    (hsDispatch : ∀ off : Nat, off < 29 → (pc+16)+.ofNat off ≠ stop)
    (hsQwords : ∀ off : Nat, off < 57 → mapHeaderDispatchTarget large (pc+16)+.ofNat off ≠ stop)
    (hsDwords : ∀ off : Nat, off < 24 → mapHeaderFourTarget large ((pc+16)+10)+.ofNat off ≠ stop)
    (hsTiny : ∀ off : Nat, off < 37 → mapHeaderNonzeroTarget large ((pc+16)+20)+.ofNat off ≠ stop)
    (hsize : 1 ≤ d.regs.r12.toNat)
    (hread : ∀ i, i < d.regs.r12.toNat → Mem.loadInt d.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 =
      some ((byte i).toNat : Int))
    (hstorage : ∀ offset width : Nat, offset+width ≤ 32 → ∃ word : Int,
      Mem.loadInt d.dmem (d.regs.r13.toBitVec+BitVec.ofNat 64 offset) width = some word)
    (hSizeWord : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8 = some (d.regs.r12.toNat : Int))
    (cont : ∀ e : MachineData,
      HeaderCopyResult owned {d with regs := {d.regs with r12 := minWord d.regs.r12 16}} byte e →
      Mem.loadInt e.dmem d.regs.r13.toBitVec 8 = some (d.regs.rax.toNat : Int) →
      Mem.loadInt e.dmem (d.regs.r13.toBitVec+8#64) 8 = some (d.regs.r12.toNat : Int) →
      runsWith execute stop post fuel ⟨e,headerCopyClose large (pc+16)⟩) :
    runsWith execute stop post (fuel+25) ⟨d,pc⟩ := by
  obtain ⟨oldPointer,hPointer⟩ := hstorage 0 8 (by decide)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] at hPointer
  refine map_header_prepare_loaded execute owned fsBase d pc stop oldPointer (fuel+21) post
    (fun e off hoff _ => hcodePrepare e off (by simp at hoff; omega)) hcPrepare hPrepareOwned
    hPointerSeparate (fun off hoff => hsPrepare off (by simp at hoff; omega)) hPointer ?_
  intro prepared hregs hmem hvec hframe hPublished
  let copyOwned := fun p => owned p ∨ ∃ i : Nat, i < 16 ∧ p=d.regs.r13.toBitVec+BitVec.ofNat 64 i
  have hCount : prepared.regs.r12.toNat=min d.regs.r12.toNat 16 := by
    simpa only [hregs,show (16 : UInt64).toNat=16 by rfl] using minWord_toNat d.regs.r12 16
  have hSourceLimit : prepared.regs.r12.toNat ≤ d.regs.r12.toNat := by
    rw [hCount]
    exact Nat.min_le_left _ _
  have hSource (i : Nat) (hi : i < prepared.regs.r12.toNat) : owned (prepared.regs.rax.toBitVec+BitVec.ofNat 64 i) := by
    simpa only [hregs] using hSourceOwned i (by omega)
  have hcCopied : HeaderCopyCode large prepared.dmem (pc+16) :=
    hcCopy.frame owned hframe hDispatchOwned hQwordsOwned hDwordsOwned hTinyOwned
  have hSeparate (p : BitVec 64) (hp : copyOwned p) (i : Nat) (hi : i < 16) :
      p ≠ (prepared.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i := by
    rcases hp with hp | ⟨j,hj,hp⟩
    · simpa only [hregs] using hHeaderSeparate p hp i hi
    · subst p
      simpa only [hregs] using native_prefix_header_disjoint d.regs.r13.toBitVec j i hj hi
  have hReadPrepared (i : Nat) (hi : i < prepared.regs.r12.toNat) :
      Mem.loadInt prepared.dmem (prepared.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int) := by
    have hkeep := loadInt_frame (prepared.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 hframe (by
      intro j hj
      have hj0 : j=0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hSource i hi)
    rw [hkeep]
    simpa only [hregs] using hread i (by omega)
  have hStoragePrepared : ∀ offset width : Nat, offset+width ≤ 16 → ∃ word : Int,
      Mem.loadInt prepared.dmem ((prepared.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 offset) width = some word := by
    rw [hmem,hregs]
    exact header_published_storage d.dmem d.regs.r13.toBitVec d.regs.rax.toBitVec.toInt hstorage
  refine header_copy_all_loaded execute copyOwned large fsBase prepared (pc+16) stop byte fuel post
    hcodeDispatch hcodeQwords hcodeDwords hcodeTiny hcCopied
    (fun i hi => Or.inl (hQwordsOwned i hi)) (fun i hi => Or.inl (hDwordsOwned i hi))
    (fun i hi => Or.inl (hTinyOwned i hi)) (fun i hi => Or.inl (hSource i hi)) hSeparate
    hsDispatch hsQwords hsDwords hsTiny
    (by rw [hCount]; exact Nat.le_min.mpr ⟨hsize,by decide⟩)
    (by rw [hCount]; exact Nat.min_le_right _ _)
    hReadPrepared hStoragePrepared ?_
  intro after hcopy
  apply cont after
  · refine ⟨?_,?_,?_,?_,?_,?_,hcopy.vectors.trans hvec,?_,?_⟩
    · simpa only [hregs] using hcopy.stack
    · simpa only [hregs] using hcopy.descriptor
    · simpa only [hregs] using hcopy.path
    · simpa only [hregs] using hcopy.map
    · simpa only [hregs] using hcopy.r14
    · simpa only [hregs] using hcopy.r15
    · exact fun p hp => (hcopy.memory p (Or.inl hp)).trans (hframe p hp)
    · simpa only [hregs] using hcopy.bytes
  · have hkeep := loadInt_frame d.regs.r13.toBitVec 8 hcopy.memory (by
      intro i hi
      exact Or.inr ⟨i,by omega,rfl⟩)
    exact hkeep.trans hPublished
  · have hSizePrepared : Mem.loadInt prepared.dmem (d.regs.r13.toBitVec+8#64) 8 = some (d.regs.r12.toNat : Int) := by
      rw [hmem,native_pointer_store_load d.dmem d.regs.r13.toBitVec d.regs.rax.toBitVec.toInt 8 8 (by decide) (by decide)]
      exact hSizeWord
    have hkeep := loadInt_frame (d.regs.r13.toBitVec+8#64) 8 hcopy.memory (by
      intro i hi
      apply Or.inr
      refine ⟨8+i,by omega,?_⟩
      simp only [BitVec.ofNat_add,BitVec.add_assoc])
    exact hkeep.trans hSizePrepared

end Mochi.Machine.Mmap
