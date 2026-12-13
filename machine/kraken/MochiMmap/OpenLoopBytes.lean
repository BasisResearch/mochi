import MochiMmap.OpenLoopFrame
import MochiMmap.OpenErrnoRetry

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The complete contiguous argument/CALL/result/errno/retry block. -/
def openLoopBytes (large : Bool) (a b c z qa qb qc qz ea eb ec ez : UInt8) : List UInt8 :=
  openArgsBytes large ++ [0xe8,a,b,c,z] ++ openResultBytes large ++
    [0xe8,qa,qb,qc,qz] ++ openErrnoBytes ea eb ec ez ++ openTagBytes large

theorem open_loop_bytes_length (large : Bool) (a b c z qa qb qc qz ea eb ec ez : UInt8) :
    (openLoopBytes large a b c z qa qb qc qz ea eb ec ez).length=(if large then 44 else 43) := by
  cases large <;> rfl

/-- A single retained code window supplies every block used by a complete
open attempt and its EINTR continuation. -/
theorem open_loop_bytes_fields (large : Bool) (a b c z qa qb qc qz ea eb ec ez : UInt8)
    {mem : DataMem} (pc callPC : Int64)
    (hCallPC : callPC=pc+.ofNat (if large then 11 else 10))
    (hc : BytesAt mem pc.toBitVec (openLoopBytes large a b c z qa qb qc qz ea eb ec ez)) :
    BytesAt mem pc.toBitVec (openArgsBytes large) ∧
    BytesAt mem callPC.toBitVec [0xe8,a,b,c,z] ∧
    BytesAt mem (callPC+5).toBitVec (openResultBytes large) ∧
    BytesAt mem (callPC+11).toBitVec [0xe8,qa,qb,qc,qz] ∧
    BytesAt mem ((callPC+11)+5).toBitVec (openErrnoBytes ea eb ec ez) ∧
    BytesAt mem ((callPC+11)+16).toBitVec (openTagBytes large) := by
  have part (bytes : List UInt8) (offset : Nat)
      (hpart : bytes=((openLoopBytes large a b c z qa qb qc qz ea eb ec ez).drop offset).take bytes.length)
      (hfit : offset+bytes.length ≤ (openLoopBytes large a b c z qa qb qc qz ea eb ec ez).length) :
      BytesAt mem (pc.toBitVec+BitVec.ofNat 64 offset) bytes :=
    bytesAt_fragment pc.toBitVec _ bytes offset hc hpart.symm hfit
  have hargs := part (openArgsBytes large) 0 (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  have hcall := part [0xe8,a,b,c,z] (if large then 11 else 10)
    (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  have hresult := part (openResultBytes large) (if large then 16 else 15)
    (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  have hquery := part [0xe8,qa,qb,qc,qz] (if large then 22 else 21)
    (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  have hdecision := part (openErrnoBytes ea eb ec ez) (if large then 27 else 26)
    (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  have htag := part (openTagBytes large) (if large then 38 else 37)
    (by cases large <;> rfl) (by cases large <;> simp [openLoopBytes,openArgsBytes,openResultBytes,openErrnoBytes,openTagBytes])
  subst callPC
  cases large <;> refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',Int64.toBitVec_ofNat,
      Bool.false_eq_true,↓reduceIte,BitVec.add_zero,BitVec.add_assoc] at *
    first | exact hargs | exact hcall | exact hresult | exact hquery | exact hdecision | exact htag


/-- Every retry frame retains the full block, including the next attempt's
argument moves and CALL, from the same selected byte window. -/
theorem OpenLoopFrame.code (owned : BitVec 64 → Prop) (large : Bool)
    (a b c z qa qb qc qz ea eb ec ez : UInt8) (before after : MachineData) (pc : Int64)
    (h : OpenLoopFrame owned before after)
    (hc : BytesAt before.dmem pc.toBitVec (openLoopBytes large a b c z qa qb qc qz ea eb ec ez))
    (hOwned : ∀ i, i < (if large then 44 else 43) → owned (pc.toBitVec+BitVec.ofNat 64 i)) :
    BytesAt after.dmem pc.toBitVec (openLoopBytes large a b c z qa qb qc qz ea eb ec ez) := by
  exact bytesAt_frame h.memory (fun i hi => hOwned i (by
    simpa only [open_loop_bytes_length] using hi)) hc

/-- The contiguous code ownership entails each retained continuation window. -/
theorem open_loop_owned_fields (owned : BitVec 64 → Prop) (large : Bool) (pc callPC : Int64)
    (hCallPC : callPC=pc+.ofNat (if large then 11 else 10))
    (hOwned : ∀ i, i < (if large then 44 else 43) → owned (pc.toBitVec+BitVec.ofNat 64 i)) :
    (∀ i, i < 6 → owned ((callPC+5).toBitVec+BitVec.ofNat 64 i)) ∧
    (∀ i, i < 5 → owned ((callPC+11).toBitVec+BitVec.ofNat 64 i)) ∧
    (∀ i, i < 11 → owned (((callPC+11)+5).toBitVec+BitVec.ofNat 64 i)) ∧
    (∀ i, i < 6 → owned (((callPC+11)+16).toBitVec+BitVec.ofNat 64 i)) := by
  have part (offset count : Nat) (hfit : offset+count ≤ (if large then 44 else 43)) :
      ∀ i, i < count → owned (pc.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 i) := by
    intro i hi
    have h := hOwned (offset+i) (by omega)
    simpa only [BitVec.add_assoc,BitVec.ofNat_add_ofNat] using h
  have hresult := part (if large then 16 else 15) 6 (by cases large <;> decide)
  have hquery := part (if large then 22 else 21) 5 (by cases large <;> decide)
  have hdecision := part (if large then 27 else 26) 11 (by cases large <;> decide)
  have htag := part (if large then 38 else 37) 6 (by cases large <;> decide)
  subst callPC
  cases large <;> refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
      show (Int64.ofNat 10+5 : Int64)=Int64.ofNat 15 by decide,
      show (Int64.ofNat 11+5 : Int64)=Int64.ofNat 16 by decide,
      show (Int64.ofNat 10+11 : Int64)=Int64.ofNat 21 by decide,
      show (Int64.ofNat 11+11 : Int64)=Int64.ofNat 22 by decide] at *
    simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat']
    first | exact hresult | exact hquery | exact hdecision | exact htag

end Mochi.Machine.Mmap
