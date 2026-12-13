import MochiMmap.HeaderSnapshot
import MochiMmap.MapHeaderDispatch
import MochiMmap.Fragments

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def headerDispatchBytes (large : Bool) : List UInt8 :=
  mapHeaderDispatchBytes large ++ mapHeaderFourBytes large ++ mapHeaderNonzeroBytes large

def headerCopyEntry (large : Bool) (pc : Int64) (count : UInt64) : Int64 :=
  if count.toNat < 8 then
    if count.toNat < 4 then mapHeaderNonzeroTarget large (pc+20)
    else mapHeaderFourTarget large (pc+10)
  else mapHeaderDispatchTarget large pc

theorem header_dispatch_length (large : Bool) : (headerDispatchBytes large).length=29 := by
  cases large <;> rfl

theorem header_dispatch_fragments (large : Bool) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (headerDispatchBytes large)) :
    BytesAt mem pc.toBitVec (mapHeaderDispatchBytes large) ∧
    BytesAt mem (pc+10).toBitVec (mapHeaderFourBytes large) ∧
    BytesAt mem (pc+20).toBitVec (mapHeaderNonzeroBytes large) := by
  have part (bytes : List UInt8) (offset : Nat)
      (hpart : ((headerDispatchBytes large).drop offset).take bytes.length=bytes)
      (hfit : offset+bytes.length ≤ (headerDispatchBytes large).length) :
      BytesAt mem (pc+.ofNat offset).toBitVec bytes := by
    simpa using bytesAt_fragment_at pc 0 offset (headerDispatchBytes large) bytes (by simpa using hc) hpart hfit
  refine ⟨?_,?_,?_⟩
  · simpa using part (mapHeaderDispatchBytes large) 0 (by cases large <;> rfl)
      (by cases large <;> decide)
  · exact part (mapHeaderFourBytes large) 10 (by cases large <;> rfl) (by cases large <;> decide)
  · exact part (mapHeaderNonzeroBytes large) 20 (by cases large <;> rfl) (by cases large <;> decide)

/-- All positive bounded counts reach the emitted bulk, four-byte or tiny
copy entry in at most six CPU instructions. Data and vectors remain exact. -/
theorem header_dispatch_all_loaded (execute : MachineState → Effects) (large : Bool)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 29 →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (headerDispatchBytes large))
    (hs : ∀ off : Nat, off < 29 → pc+.ofNat off ≠ stop)
    (hlo : 1 ≤ d.regs.r12.toNat) (hhi : d.regs.r12.toNat ≤ 16)
    (cont : ∀ status : StatusFlags, runsWith execute stop post fuel
      ⟨{d with status := status},headerCopyEntry large pc d.regs.r12⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  have hcodeAt (e : MachineData) (start off : Nat) (hoff : start+off < 29) :
      execute ⟨e,(pc+.ofNat start)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+.ofNat start)+.ofNat off⟩ := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using hcode e (start+off) hoff
  have hsAt (start off : Nat) (hoff : start+off < 29) :
      (pc+.ofNat start)+.ofNat off ≠ stop := by
    simpa only [Int64.ofNat_add,Int64.add_assoc] using hs (start+off) hoff
  have hCount : (d.regs.r12.toBitVec.take 32).toNat=d.regs.r12.toNat := by
    simp only [BitVec.take,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,UInt64.toNat_toBitVec]
    exact Nat.mod_eq_of_lt (by omega)
  rcases header_dispatch_fragments large pc hc with ⟨hc0,hc10,hc20⟩
  refine map_header_dispatch_loaded execute large fsBase d pc stop (fuel+4) post
    (fun e off hoff _ => hcode e off (by simp at hoff; omega)) hc0
    (fun off hoff => hs off (by simp at hoff; omega)) ?_
  intro status
  rw [hCount]
  by_cases h8 : d.regs.r12.toNat < 8
  · simp only [h8,↓reduceIte]
    refine map_header_four_loaded execute large fsBase {d with status := status} (pc+10) stop (fuel+2) post
      (fun e off hoff _ => hcodeAt e 10 off (by simp at hoff; omega)) hc10
      (fun off hoff => hsAt 10 off (by simp at hoff; omega)) ?_
    intro statusFour
    change runsWith execute stop post (fuel+2) ⟨{d with status := statusFour},
      if (d.regs.r12.toBitVec.take 8 &&& 4#8)=0#8 then (pc+10)+10 else mapHeaderFourTarget large (pc+10)⟩
    simp only [header_count_four_iff d.regs.r12 (by omega)]
    by_cases h4 : d.regs.r12.toNat < 4
    · simp only [h4,↓reduceIte,Int64.add_assoc,show (10+10 : Int64)=20 by decide]
      refine map_header_nonzero_loaded execute large fsBase {d with status := statusFour} (pc+20) stop fuel post
        (fun e off hoff _ => hcodeAt e 20 off (by simp at hoff; omega)) hc20
        (fun off hoff => hsAt 20 off (by simp at hoff; omega)) ?_
      intro statusNonzero
      change runsWith execute stop post fuel ⟨{d with status := statusNonzero},
        if d.regs.r12.toBitVec.take 32=0#32 then (pc+20)+9 else mapHeaderNonzeroTarget large (pc+20)⟩
      have hnz : d.regs.r12.toBitVec.take 32 ≠ 0#32 := by
        intro hz
        have h := congrArg BitVec.toNat hz
        rw [hCount] at h
        simp only [BitVec.toNat_ofNat] at h
        omega
      simpa only [hnz,↓reduceIte,headerCopyEntry,h8,h4] using cont statusNonzero
    · simp only [h4,↓reduceIte]
      apply runsWith_fuel_mono (n := fuel) (by omega)
      simpa only [headerCopyEntry,h8,h4,↓reduceIte] using cont statusFour
  · simp only [h8,↓reduceIte]
    apply runsWith_fuel_mono (n := fuel) (by omega)
    simpa only [headerCopyEntry,h8,↓reduceIte] using cont status

end Mochi.Machine.Mmap
