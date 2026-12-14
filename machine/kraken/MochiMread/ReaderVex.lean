import MochiMread.ReaderMemcpy

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem scalar_reject_c4 (pc : Int64) (tail : List UInt8) :
    decodeFillScalar pc (0xc4::tail)=none := by
  cases tail <;> rfl

theorem scalar_reject_c5 (pc : Int64) (tail : List UInt8) :
    decodeFillScalar pc (0xc5::tail)=none := by
  cases tail <;> rfl

theorem divide_reject_c4 (tail : List UInt8) : decodeDivide64 (0xc4::tail)=none := by
  cases tail <;> rfl

theorem divide_reject_c5 (tail : List UInt8) : decodeDivide64 (0xc5::tail)=none := by
  cases tail <;> rfl

theorem scalar_fetch_reject_head (read : Nat → Option UInt8) (pc : Int64) (head : UInt8)
    (reject : ∀ tail, decodeFillScalar pc (head::tail)=none) (fuel : Nat) (tail : List UInt8) :
    fetchAuxWith decodeFillScalar read pc fuel (head::tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [fetchAuxWith,exactWith,reject]
  | succ fuel induction =>
    simp only [fetchAuxWith,exactWith,reject]
    cases fetched : read (head::tail).length with
    | none => rfl
    | some byte =>
      change fetchAuxWith decodeFillScalar read pc fuel (head::(tail++[byte]))=none
      exact induction (tail++[byte])

theorem divide_fetch_reject_head (read : Nat → Option UInt8) (head : UInt8)
    (reject : ∀ tail, decodeDivide64 (head::tail)=none) (fuel : Nat) (tail : List UInt8) :
    divide64FetchAux read fuel (head::tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [divide64FetchAux,divide64Exact,reject]
  | succ fuel induction =>
    simp only [divide64FetchAux,divide64Exact,reject]
    cases fetched : read (head::tail).length with
    | none => rfl
    | some byte =>
      change divide64FetchAux read fuel (head::(tail++[byte]))=none
      exact induction (tail++[byte])

theorem scalar_fetch_reject_vex (data : MachineData) (pc : Int64)
    (hasVex : data.dmem.get? pc.toBitVec=some 0xc4 ∨ data.dmem.get? pc.toBitVec=some 0xc5) :
    fetchFillScalar data.dmem pc=none := by
  change fetchAuxWith decodeFillScalar (fun index => data.dmem.get? (pc.toBitVec+BitVec.ofNat 64 index)) pc 15 []=none
  have empty : exactWith decodeFillScalar pc []=none := by rfl
  rw [fetchAuxWith,empty]
  simp only [List.length_nil,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  rcases hasVex with four | five
  · rw [four]
    exact scalar_fetch_reject_head _ pc 0xc4 (scalar_reject_c4 pc) 14 []
  · rw [five]
    exact scalar_fetch_reject_head _ pc 0xc5 (scalar_reject_c5 pc) 14 []

theorem divide_fetch_reject_vex (data : MachineData) (pc : Int64)
    (hasVex : data.dmem.get? pc.toBitVec=some 0xc4 ∨ data.dmem.get? pc.toBitVec=some 0xc5) :
    divide64Fetch data.dmem pc=none := by
  change divide64FetchAux (fun index => data.dmem.get? (pc.toBitVec+BitVec.ofNat 64 index)) 15 []=none
  have empty : divide64Exact []=none := by rfl
  rw [divide64FetchAux,empty]
  simp only [List.length_nil,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  rcases hasVex with four | five
  · rw [four]
    exact divide_fetch_reject_head _ 0xc4 divide_reject_c4 14 []
  · rw [five]
    exact divide_fetch_reject_head _ 0xc5 divide_reject_c5 14 []

theorem stepReader_vex (data : MachineData) (pc : Int64)
    (hasVex : data.dmem.get? pc.toBitVec=some 0xc4 ∨ data.dmem.get? pc.toBitVec=some 0xc5) :
    stepReader ⟨data,pc⟩=stepFillUsing fetchFillScalar ⟨data,pc⟩ := by
  simp only [stepReader,scalar_fetch_reject_vex data pc hasVex,divide_fetch_reject_vex data pc hasVex]

end Mochi.Machine.Mread
