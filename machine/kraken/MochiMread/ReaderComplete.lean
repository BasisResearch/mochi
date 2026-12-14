import MochiMread.ReaderVex

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem runsWith_engine_refinement (before after : MachineState → Effects)
    (refines : ∀ state goal, (before state).All goal → (after state).All goal)
    (stop : Int64) (post : MachineState → Prop) (fuel : Nat) (state : MachineState)
    (completed : runsWith before stop post fuel state) :
    runsWith after stop post fuel state := by
  induction fuel generalizing state with
  | zero => simpa only [runsWith] using completed
  | succ fuel induction =>
    by_cases reached : state.pc=stop
    · simpa only [runsWith,reached,↓reduceIte] using completed
    · have next : (before state).All (runsWith before stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      simp only [runsWith,reached,↓reduceIte]
      apply refines
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

theorem stepReader_extends_rows (state : MachineState) (goal : MachineState → Prop)
    (completed : (stepRows state).All goal) : (stepReader state).All goal := by
  cases scalar : fetchFillScalar state.data.dmem state.pc with
  | some decoded => simpa only [stepRows,stepReader,scalar] using completed
  | none =>
    cases division : divide64Fetch state.data.dmem state.pc with
    | some decoded => simpa only [stepRows,stepReader,scalar,division] using completed
    | none => simp only [stepRows,scalar,division,Effects.All] at completed

theorem stepReader_extends_fill (state : MachineState) (goal : MachineState → Prop)
    (completed : (stepFillUsing fetchFillScalar state).All goal) : (stepReader state).All goal := by
  by_cases hasVex : state.data.dmem.get? state.pc.toBitVec=some 0xc4 ∨
      state.data.dmem.get? state.pc.toBitVec=some 0xc5
  · rw [stepReader_vex state.data state.pc hasVex]
    exact completed
  · have four := (not_or.mp hasVex).1
    have five := (not_or.mp hasVex).2
    rw [step_fill_using_scalar fetchFillScalar state four five] at completed
    cases scalar : fetchFillScalar state.data.dmem state.pc with
    | some decoded => simpa only [stepReader,stepWith,scalar] using completed
    | none => simp only [stepWith,scalar,Effects.All] at completed

/-- The combined reader ISA inherits the complete fill result and instruction bound. -/
theorem reader_memset_reader_runs (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < data.regs.rdx.toNat →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 207 → base+.ofNat offset ≠ stop)
    (writable : ∀ offset, offset < data.regs.rdx.toNat → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepReader stop
      (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8))
      (5*data.regs.rdx.toNat+100) ⟨data,base⟩ := by
  exact runsWith_engine_refinement (stepFillUsing fetchFillScalar) stepReader stepReader_extends_fill
    stop (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8)) (5*data.regs.rdx.toNat+100) ⟨data,base⟩
    (reader_memset_runs owned data base stop code codeOwned stackOwned disjoint outside writable returnWord)


/-- Finite rows execution transfers to the combined reader ISA. -/
theorem reader_rows_reader_refines (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes output : ByteArray) (payload : UInt64) (old : Int)
    (mapped : MappedBuffer data.dmem data.regs.rdi payload bytes)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 56 → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (positive : 0 < data.regs.rsi.toNat)
    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith stepReader stop (fun final => ∃ result : Nat,
      (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run output=(Except.ok result,output) ∧
      U8Result {data with dmem := if 16 ≤ bytes.size then (nearCallData data (base+34)).dmem else data.dmem}
        result.toUInt64 final) 16 ⟨data,base⟩ := by
  exact runsWith_engine_refinement stepRows stepReader stepReader_extends_rows stop _ 16 ⟨data,base⟩
    (reader_rows_refines owned data base stop bytes output payload old mapped code helperCode codeOwned helperOwned
      headerOwned stackOwned disjoint outside helperOutside positive countValid slot returnWord)

end Mochi.Machine.Mread
