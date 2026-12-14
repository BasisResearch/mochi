import MochiMread.NeedCountExec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith

theorem need_count_short_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,36] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 15)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 4 ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide)) (need_count_fetch_0 base code) ?_
  simp_mmap_at
  simp only [sizeWord,Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (size.toNat : Int))=size := by simp
  rw [native]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (need_count_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 8 (by decide)) (need_count_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-15#64=0#64 ↔ size.toNat=15 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : size.toNat < 15 ∨ size.toBitVec-15#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 36 (by decide)) (need_count_fetch_36 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

theorem need_count_success_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : ∀ offset : Nat, offset ∈ [31,34,36] → base+.ofNat offset ≠ stop)
    (countValid : data.regs.rax.toNat ≤ data.regs.rdx.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 3 ⟨data,base+31⟩ := by
  refine runsWith_reader_scalar_step executor (outside 31 (by decide)) (need_count_fetch_31 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (need_count_fetch_34 base code) ?_
  simp_mmap_at
  have guard : ¬data.regs.rdx.toNat < data.regs.rax.toNat := by omega
  simp only [guard,↓reduceIte,Effects.All,show (34+2 : Int64)=36 by rfl]
  refine runsWith_reader_scalar_step executor (outside 36 (by decide)) (need_count_fetch_36 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

theorem need_count_long_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerNeedCountBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-832).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 42 → base+.ofNat offset ≠ stop)
    (helperOutside : base-832 ≠ stop ∧ (base-832)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (countValid : count.toNat ≤ (size.toNat-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result {data with dmem := (nearCallData data (base+31)).dmem} count)
      13 ⟨data,base⟩ := by
  refine need_count_header_exec execute executor owned data base stop size payload count old 3 _ code helperCode
    helperOwned headerOwned disjoint ?_ helperOutside sizeWord pointerWord headerWord long slot ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro readData memory vectors registers frame
    have readStack : readData.regs.rsp=data.regs.rsp := by rw [registers]
    have readCount : readData.regs.rax=count := by rw [registers]
    have readCapacity : readData.regs.rdx=UInt64.ofBitVec (size.toBitVec >>> 3)-2 := by rw [registers]
    have callerFrame : WordFrame {data with dmem := (nearCallData data (base+31)).dmem} readData := by
      constructor
      · exact memory
      · exact vectors
      · exact readStack
      all_goals rw [registers]
    have returned := need_count_success_exec execute executor readData base stop
      (bytesAt_frame frame codeOwned code) (by
        intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)
      (by simpa only [readCount,readCapacity,rows_capacity_value size long] using countValid)
      (by rw [readStack,loadInt_frame _ 8 frame stackOwned]; exact returnWord)
    have completed := runsWith_post_mono (fun final result => callerFrame.result result) returned
    simpa only [readCount] using completed

/-- All successful count validations preserve the old Lean rows action and the caller frame. -/

theorem need_count_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes output : ByteArray) (payload : UInt64) (old : Int)
    (mapped : MappedBuffer data.dmem data.regs.rdi payload bytes)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerNeedCountBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-832).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 42 → base+.ofNat offset ≠ stop)
    (helperOutside : base-832 ≠ stop ∧ (base-832)+4 ≠ stop)
    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final =>
      (Mochi.Disk.R2.Read.rows bytes 1).run output=(Except.ok (Mochi.Disk.rdU64 bytes 8),output) ∧
      ∃ value, U8Result {data with dmem := if 16 ≤ bytes.size then (nearCallData data (base+31)).dmem else data.dmem}
        value final) 13 ⟨data,base⟩ := by
  have sizeExact : bytes.size.toUInt64.toNat=bytes.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have bound := mapped.lengthBound
    omega
  have spec : (Mochi.Disk.R2.Read.rows bytes 1).run output=(Except.ok (Mochi.Disk.rdU64 bytes 8),output) := by
    simpa only [Nat.div_one] using rows_valid_spec bytes output 1 countValid
  by_cases long : 16 ≤ bytes.size
  · let count := (Mochi.Disk.rdU64 bytes 8).toUInt64
    have countExact : count.toNat=Mochi.Disk.rdU64 bytes 8 := by
      change (Mochi.Disk.rdU64 bytes 8).toUInt64.toNat=_
      rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (rdU64_bound bytes 8)
    apply runsWith_post_mono (h := need_count_long_exec execute executor owned data base stop bytes.size.toUInt64 payload count old
      code helperCode codeOwned helperOwned headerOwned stackOwned disjoint outside helperOutside
      (by simpa only [sizeExact] using mapped.sizeWord) mapped.pointerWord
      (by simpa only [countExact] using mapped.load_word 8 (by omega)) (by omega)
      (by simpa only [countExact,sizeExact,show ¬bytes.size < 16 by omega,↓reduceIte] using countValid)
      slot returnWord)
    intro final result
    exact ⟨spec,count,by simpa only [long,↓reduceIte] using result⟩
  · apply runsWith_fuel_mono (n := 4) (by decide)
    apply runsWith_post_mono (h := need_count_short_exec execute executor data base stop bytes.size.toUInt64 code
      (by
        intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)
      (by simpa only [sizeExact] using mapped.sizeWord) (by omega) returnWord)
    intro final result
    exact ⟨spec,data.regs.rax,by simpa only [long,↓reduceIte] using result⟩

end Mochi.Machine.Mread
