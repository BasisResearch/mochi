import MochiMread.ReaderDivide

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

def divide64Exact (bytes : List UInt8) : Option Divide64Decoded :=
  match decodeDivide64 bytes with
  | some (decoded,[]) => some decoded
  | _ => none

def divide64FetchAux (read : Nat → Option UInt8) : Nat → List UInt8 → Option Divide64Decoded
  | fuel, bytes =>
    match divide64Exact bytes with
    | some decoded => some decoded
    | none => match fuel with
      | 0 => none
      | n+1 => match read bytes.length with
        | none => none
        | some byte => divide64FetchAux read n (bytes ++ [byte])

def divide64Fetch (mem : DataMem) (pc : Int64) : Option Divide64Decoded :=
  divide64FetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

def stepRows (state : MachineState) : Effects :=
  match fetchFillScalar state.data.dmem state.pc with
  | some decoded => instruction decoded state
  | none => match divide64Fetch state.data.dmem state.pc with
    | some decoded => divide64Instruction decoded state
    | none => .unimplemented "unsupported reader scalar instruction bytes"

theorem step_rows_scalar (data : MachineData) (pc : Int64) (decoded : Decoded)
    (fetched : fetchFillScalar data.dmem pc=some decoded) :
    stepRows ⟨data,pc⟩=stepWith fetchFillScalar ⟨data,pc⟩ := by
  simp only [stepRows,stepWith,fetched]

theorem step_rows_divide (data : MachineData) (pc : Int64) (decoded : Divide64Decoded)
    (scalar : fetchFillScalar data.dmem pc=none)
    (fetched : divide64Fetch data.dmem pc=some decoded) :
    stepRows ⟨data,pc⟩=divide64Instruction decoded ⟨data,pc⟩ := by
  simp only [stepRows,scalar,fetched]

theorem divide64_fetchAux_of_bytes {read : Nat → Option UInt8} {code : List UInt8}
    (loaded : ∀ i, i < code.length → read i=code[i]?)
    {fuel : Nat} {bytes : List UInt8} {decoded : Divide64Decoded}
    (fetched : divide64FetchAux (fun i => code[i]?) fuel bytes=some decoded) :
    divide64FetchAux read fuel bytes=some decoded := by
  induction fuel generalizing bytes with
  | zero =>
    cases exactBytes : divide64Exact bytes <;>
      simpa [divide64FetchAux,exactBytes] using fetched
  | succ n induction =>
    cases exactBytes : divide64Exact bytes with
    | some instruction => simpa [divide64FetchAux,exactBytes] using fetched
    | none =>
      cases nextByte : code[bytes.length]? with
      | none => simp [divide64FetchAux,exactBytes,nextByte] at fetched
      | some byte =>
        have small : bytes.length < code.length := List.getElem?_eq_some_iff.mp nextByte |>.1
        have readByte := (loaded bytes.length small).trans nextByte
        simp only [divide64FetchAux,exactBytes,nextByte] at fetched
        simpa only [divide64FetchAux,exactBytes,readByte] using induction fetched

theorem divide64_fetch_of_loaded_at {mem : DataMem} {base : Int64} {code : List UInt8}
    (loaded : BytesAt mem base.toBitVec code) (pc : Nat) (small : pc < code.length)
    {decoded : Divide64Decoded}
    (fetched : divide64FetchAux (fun i => (code.drop pc)[i]?) 15 []=some decoded) :
    divide64Fetch mem (base+.ofNat pc)=some decoded := by
  apply divide64_fetchAux_of_bytes (code := code.drop pc) ?_ fetched
  intro index bounded
  have selected : pc+index < code.length := by
    simp only [List.length_drop] at bounded
    omega
  have readByte := loaded (pc+index) selected
  change mem.get? (base.toBitVec+BitVec.ofNat 64 (pc+index))=some code[pc+index]! at readByte
  have address : (base+Int64.ofNat pc).toBitVec+BitVec.ofNat 64 index=
      base.toBitVec+BitVec.ofNat 64 (pc+index) := by
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  rw [address,readByte]
  rw [List.getElem?_drop,List.getElem?_eq_getElem selected,getElem!_pos code (pc+index) selected]

theorem rows_fetch_divide {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    divide64Fetch mem (base+41)=some ⟨3,.rcx⟩ := by
  exact divide64_fetch_of_loaded_at code 41 (by decide) (by rfl)

theorem fetchAuxWith_read_congr (decode : ByteDecoder) (first second : Nat → Option UInt8)
    (pc : Int64) (fuel : Nat) (bytes : List UInt8)
    (same : ∀ index, index < bytes.length+fuel → first index=second index) :
    fetchAuxWith decode first pc fuel bytes=fetchAuxWith decode second pc fuel bytes := by
  induction fuel generalizing bytes with
  | zero => simp only [fetchAuxWith]
  | succ fuel induction =>
    cases decoded : exactWith decode pc bytes with
    | some instruction => simp only [fetchAuxWith,decoded]
    | none =>
      simp only [fetchAuxWith,decoded]
      rw [same bytes.length (by omega)]
      cases read : second bytes.length with
      | none => rfl
      | some byte =>
        apply induction
        intro index small
        apply same
        simp only [List.length_append,List.length_singleton] at small
        omega

theorem rows_scalar_divide_rejected {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+41)=none := by
  change fetchAuxWith decodeFillScalar
    (fun index => mem.get? ((base+41).toBitVec+BitVec.ofNat 64 index)) (base+41) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _
    (fun index => (readerRowsBytes.drop 41)[index]?) (base+41) 15 [] (by
      intro index small
      have bounded : 41+index < readerRowsBytes.length := by
        change index < 15 at small
        change 41+index < 56
        omega
      have selected := code (41+index) bounded
      have address : (base+41).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (41+index) := by
        simp [BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerRowsBytes (41+index) bounded])]
  rfl

structure ReaderScalarExecutor (execute : MachineState → Effects) : Prop where
  scalar : ∀ (data : MachineData) (pc : Int64) (decoded : Decoded),
    fetchFillScalar data.dmem pc=some decoded →
    execute ⟨data,pc⟩=stepWith fetchFillScalar ⟨data,pc⟩
  divide : ∀ (data : MachineData) (pc : Int64) (decoded : Divide64Decoded),
    fetchFillScalar data.dmem pc=none → divide64Fetch data.dmem pc=some decoded →
    execute ⟨data,pc⟩=divide64Instruction decoded ⟨data,pc⟩

theorem ReaderScalarExecutor.rows : ReaderScalarExecutor stepRows :=
  ⟨step_rows_scalar,step_rows_divide⟩

/-- Decode each scalar, DIV or VEX instruction from the current RAM. -/
def stepReader (state : MachineState) : Effects :=
  match fetchFillScalar state.data.dmem state.pc with
  | some decoded => instruction decoded state
  | none => match divide64Fetch state.data.dmem state.pc with
    | some decoded => divide64Instruction decoded state
    | none => stepFillUsing fetchFillScalar state

theorem ReaderScalarExecutor.reader : ReaderScalarExecutor stepReader := by
  constructor
  · intro data pc decoded fetched
    simp only [stepReader,stepWith,fetched]
  · intro data pc decoded scalar fetched
    simp only [stepReader,scalar,fetched]

theorem runsWith_reader_scalar_step {execute : MachineState → Effects}
    (executor : ReaderScalarExecutor execute)
    {data : MachineData} {pc stop : Int64} {decoded : Decoded}
    {fuel : Nat} {post : MachineState → Prop}
    (outside : pc ≠ stop)
    (fetched : fetchFillScalar data.dmem pc=some decoded)
    (next : (instruction decoded ⟨data,pc⟩).All (runsWith execute stop post fuel)) :
    runsWith execute stop post (fuel+1) ⟨data,pc⟩ := by
  exact runsWith_step (executor.scalar data pc decoded fetched) outside fetched next

theorem runsWith_rows_scalar_step {data : MachineData} {pc stop : Int64} {decoded : Decoded}
    {fuel : Nat} {post : MachineState → Prop}
    (outside : pc ≠ stop)
    (fetched : fetchFillScalar data.dmem pc=some decoded)
    (next : (instruction decoded ⟨data,pc⟩).All (runsWith stepRows stop post fuel)) :
    runsWith stepRows stop post (fuel+1) ⟨data,pc⟩ := by
  exact runsWith_reader_scalar_step ReaderScalarExecutor.rows outside fetched next

theorem rows_word_continue (data : MachineData) (pc returnPC stop : Int64) (value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem pc.toBitVec readWordBytes)
    (outside : pc ≠ stop ∧ pc+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some returnPC.toInt)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value),rsp := data.regs.rsp+8} →
      runsWith stepRows stop post fuel ⟨current,returnPC⟩) :
    runsWith stepRows stop post (fuel+2) ⟨data,pc⟩ := by
  have load : fetchFillScalar data.dmem pc=some ⟨4,regular .W64 (.mov (reg .rax .W64)
      (.mem {base := some (.reg .rdi),idx := some ⟨.rsi,.W8⟩,disp := .int64 0}))⟩ := by
    change fetchWith decodeFillScalar data.dmem pc=_
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)
  have ret : fetchFillScalar data.dmem (pc+4)=some ⟨1,regular .W64 .ret⟩ := by
    exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)
  refine runsWith_rows_scalar_step outside.1 load ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  refine runsWith_rows_scalar_step outside.2 ret ?_
  simp_mmap_at
  simp only [returnWord,Effects.All,Int64.ofBitVec_toBitVec,Int64.ofInt_toInt]
  apply resume
  · rfl
  · rfl
  · rfl

end Mochi.Machine.Mread
