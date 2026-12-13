import MochiMmap.MapHeaderBulkCode
import MochiMmap.MapHeaderQwords
import MochiMmap.MemoryReadable

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def mapHeaderBulkRegs (d : MachineData) (first last : List UInt8) : Reg64s :=
  { d.regs with
    rdx := 8
    r12 := if d.regs.r12.toNat=8 then 7 else 8
    rcx := if d.regs.r12.toNat=8 then .ofBitVec (BitVec.ofInt 64 (Int.ofBytes last)) else 0
    rsi := if d.regs.r12.toNat=8 then d.regs.rsi else .ofBitVec (BitVec.ofInt 64 (Int.ofBytes first)) }

/-- The complete fetched bulk header copy executes at most fifteen CPU
instructions. Eight bytes use the last word alone. Larger headers use one
first-word iteration. Both possibly overlapping writes are exact. -/
theorem map_header_bulk_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (first last : List UInt8) (oldLast oldFirst : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 57 →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mapHeaderBulkBytes large))
    (hCodeOwned : ∀ i, i < 57 → owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hFirstOwned : ∀ i, i < 8 → owned (d.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hseparate : ∀ p, owned p → ∀ i, i < 16 →
      p ≠ (d.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i)
    (hs : ∀ off : Nat, off < 57 → pc+.ofNat off ≠ stop)
    (hlo : 8 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 16)
    (hfirst : first.length=8) (hlast : last.length=8)
    (hReadLast : Mem.loadInt d.dmem (d.regs.rax.toBitVec+d.regs.r12.toBitVec-8#64) 8 = some (Int.ofBytes last))
    (hReadFirst : Mem.loadInt d.dmem d.regs.rax.toBitVec 8 = some (Int.ofBytes first))
    (hWriteLast : Mem.loadInt d.dmem (d.regs.r13.toBitVec+d.regs.r12.toBitVec+8#64) 8 = some oldLast)
    (hWriteFirst : Mem.loadInt d.dmem (d.regs.r13.toBitVec+16#64) 8 = some oldFirst)
    (cont : ∀ e : MachineData, e.regs = mapHeaderBulkRegs d first last →
      e.dmem = mapHeaderQwordMemory d.dmem (d.regs.r13.toBitVec+16#64) d.regs.r12.toNat first last →
      e.zmms = d.zmms → runsWith execute stop post fuel ⟨e,mapHeaderBulkTarget large pc⟩) :
    runsWith execute stop post (fuel+15) ⟨d,pc⟩ := by
  let n := d.regs.r12.toNat
  let header := d.regs.r13.toBitVec+16#64
  have hcodeAt (e : MachineData) (start off : Nat) (hoff : start+off < 57) :
      execute ⟨e,(pc+.ofNat start)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+.ofNat start)+.ofNat off⟩ := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using hcode e (start+off) hoff
  have hsAt (start off : Nat) (hoff : start+off < 57) :
      (pc+.ofNat start)+.ofNat off ≠ stop := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using hs (start+off) hoff
  have hWord : d.regs.r12.toBitVec = BitVec.ofNat 64 n := by
    change d.regs.r12.toBitVec = BitVec.ofNat 64 d.regs.r12.toBitVec.toNat
    exact (BitVec.ofNat_toNat 64 d.regs.r12.toBitVec).symm
  have hLastAddress : d.regs.r13.toBitVec+d.regs.r12.toBitVec+8#64 = header+BitVec.ofNat 64 (n-8) := by
    rw [hWord]
    have hn : n+8=16+(n-8) := by omega
    calc
      _ = d.regs.r13.toBitVec+BitVec.ofNat 64 (n+8) := by simp [BitVec.ofNat_add,BitVec.add_assoc]
      _ = d.regs.r13.toBitVec+BitVec.ofNat 64 (16+(n-8)) := by rw [hn]
      _ = _ := by simp [header,BitVec.ofNat_add,BitVec.add_assoc]
  rcases map_header_bulk_fragments large pc hc with ⟨hc0,hc7,_,_,_,_,_,_⟩
  refine map_header_count_loaded execute fsBase d pc stop (fuel+13) post
    (fun e off hoff _ => hcode e off (by simp at hoff; omega)) hc0
    (fun off hoff => hs off (by simp at hoff; omega)) ?_
  intro countStatus
  rw [header_count_low32 d.regs.r12 hhi,header_count_sub_one d.regs.r12 (by omega) hhi]
  let counted := { d with
    regs := { d.regs with rdx := d.regs.r12, r12 := .ofBitVec (BitVec.ofNat 64 (n-1)) }
    status := countStatus }
  change runsWith execute stop post (fuel+13) ⟨counted,pc+7⟩
  refine map_header_last_word_loaded execute owned fsBase counted (pc+7) stop last oldLast
    (fuel+11) post (fun e off hoff _ => hcodeAt e 7 off (by simp at hoff; omega)) hc7
    (fun off hoff => hsAt 7 off (by simp at hoff; omega)) hlast hReadLast hWriteLast ?_ ?_
  · intro p hp i hi
    change p ≠ d.regs.r13.toBitVec+d.regs.r12.toBitVec+8#64+BitVec.ofNat 64 i
    rw [hLastAddress,BitVec.add_assoc,←BitVec.ofNat_add]
    exact hseparate p hp (n-8+i) (by omega)
  · intro e hregs hmem hvec _ hframe _
    simp only [Int64.add_assoc,show (7+10 : Int64)=17 by decide]
    have hcE : BytesAt e.dmem pc.toBitVec (mapHeaderBulkBytes large) :=
      bytesAt_frame hframe (fun i hi => hCodeOwned i (by simpa only [map_header_bulk_length] using hi)) hc
    rcases map_header_bulk_fragments large pc hcE with ⟨_,_,hc17,hc27,hc33,hc38,_,_⟩
    refine map_header_eight_loaded execute large fsBase e (pc+17) stop (fuel+9) post
      (fun u off hoff _ => hcodeAt u 17 off (by simp at hoff; omega)) hc17
      (fun off hoff => hsAt 17 off (by simp at hoff; omega)) ?_
    intro testStatus
    let checked := { e with status := testStatus }
    have hLow : e.regs.r12.toBitVec.take 32 = BitVec.ofNat 32 (n-1) := by
      rw [hregs]
      change (BitVec.ofNat 64 (n-1)).take 32 = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.take,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofNat]
      omega
    have hDecision : (e.regs.r12.toBitVec.take 32).toNat < 8 ↔ n=8 := by
      rw [hLow]
      simp only [BitVec.toNat_ofNat]
      omega
    by_cases hn8 : n=8
    · simp only [hDecision,hn8,↓reduceIte,map_header_bulk_eight_target]
      apply runsWith_fuel_mono (n := fuel) (by omega)
      apply cont checked
      · have hr12 : d.regs.r12 = 8 := UInt64.toNat_inj.mp hn8
        simp [checked,hregs,counted,mapHeaderBulkRegs,hr12,n]
      · change e.dmem = mapHeaderQwordMemory d.dmem header n first last
        rw [mapHeaderQwordMemory,ite_eq_left hn8]
        simpa only [counted,hLastAddress] using hmem
      · exact hvec
    · simp only [hDecision,hn8,↓reduceIte,Int64.add_assoc,show (17+10 : Int64)=27 by decide]
      have hn9 : 9 ≤ n := by omega
      have hMask : ((checked.regs.r12.toBitVec.take 32) &&& 0xfffffff8#32).zeroExtend 64 = 8#64 := by
        change ((e.regs.r12.toBitVec.take 32) &&& 0xfffffff8#32).zeroExtend 64 = 8#64
        rw [hLow,header_count_aligned n hn9 hhi]
        rfl
      refine map_header_align_loaded execute fsBase checked (pc+27) stop (fuel+7) post
        (fun u off hoff _ => hcodeAt u 27 off (by simp at hoff; omega)) hc27
        (fun off hoff => hsAt 27 off (by simp at hoff; omega)) ?_
      intro af
      rw [hMask]
      simp only [Int64.add_assoc,show (27+6 : Int64)=33 by decide]
      let aligned := { checked with
        regs := { checked.regs with rdx := 0, r12 := 8 }
        status := ⟨false,true,af,true,false,false⟩ }
      change runsWith execute stop post (fuel+7) ⟨aligned,pc+33⟩
      refine map_header_advance_loaded execute fsBase aligned (pc+33) stop (fuel+5) post
        (fun u off hoff _ => hcodeAt u 33 off (by simp at hoff; omega)) hc33
        (fun off hoff => hsAt 33 off (by simp at hoff; omega)) rfl ?_
      intro advanceStatus
      simp only [Int64.add_assoc,show (33+5 : Int64)=38 by decide]
      let advanced := { aligned with regs := { aligned.regs with rcx := 0, rdx := 8 },status := advanceStatus }
      change runsWith execute stop post (fuel+5) ⟨advanced,pc+38⟩
      have hReadE : Mem.loadInt e.dmem d.regs.rax.toBitVec 8 = some (Int.ofBytes first) :=
        (loadInt_frame _ 8 hframe hFirstOwned).trans hReadFirst
      obtain ⟨oldNewFirst,hNewFirst⟩ : ∃ oldNewFirst : Int, Mem.loadInt e.dmem header 8 = some oldNewFirst := by
        rw [hmem]
        exact store_int_readable_word d.dmem _ header 8 8 _ oldFirst hWriteFirst
      refine map_header_first_word_loaded execute owned fsBase advanced (pc+38) stop first oldNewFirst
        (fuel+3) post (fun u off hoff _ => hcodeAt u 38 off (by simp at hoff; omega)) hc38
        (fun off hoff => hsAt 38 off (by simp at hoff; omega)) hfirst ?_ ?_ ?_ ?_
      · simpa [advanced,aligned,checked,hregs,counted] using hReadE
      · simpa [advanced,aligned,checked,hregs,counted,header] using hNewFirst
      · intro p hp i hi
        simpa [advanced,aligned,checked,hregs,counted,header] using hseparate p hp i (by omega)
      · intro f hregsF hmemF hvecF _ hframeF _
        simp only [Int64.add_assoc,show (38+9 : Int64)=47 by decide]
        have hcF : BytesAt f.dmem pc.toBitVec (mapHeaderBulkBytes large) :=
          bytesAt_frame hframeF (fun i hi => hCodeOwned i (by simpa only [map_header_bulk_length] using hi)) hcE
        rcases map_header_bulk_fragments large pc hcF with ⟨_,_,_,_,_,_,hc47,hc52⟩
        refine map_header_finish_loaded execute fsBase f (pc+47) stop (fuel+1) post
          (fun u off hoff _ => hcodeAt u 47 off (by simp at hoff; omega)) hc47
          (fun off hoff => hsAt 47 off (by simp at hoff; omega)) ?_ ?_ ?_
        · simp [hregsF,advanced,aligned]
        · simp [hregsF,advanced,aligned]
        · simp only [Int64.add_assoc,show (47+5 : Int64)=52 by decide]
          refine map_header_done_loaded execute large fsBase _ (pc+52) stop fuel post
            (by simpa using hcode _ 52 (by decide)) hc52 (by simpa using hs 52 (by decide)) ?_
          rw [map_header_bulk_done_target]
          apply cont
          · have hn8' : d.regs.r12.toNat ≠ 8 := hn8
            simp [hregsF,advanced,aligned,checked,hregs,counted,mapHeaderBulkRegs,hn8']
          · have hmemFirst : f.dmem = Mem.storeInt e.dmem header 8 (BitVec.ofInt 64 (Int.ofBytes first)).toInt := by
              simpa [advanced,aligned,checked,hregs,counted,header] using hmemF
            change f.dmem = mapHeaderQwordMemory d.dmem header n first last
            rw [hmemFirst,mapHeaderQwordMemory,ite_eq_right hn8]
            apply congrArg (fun m => Mem.storeInt m header 8 (BitVec.ofInt 64 (Int.ofBytes first)).toInt)
            simpa only [counted,hLastAddress] using hmem
          · exact hvecF.trans hvec

end Mochi.Machine.Mmap
