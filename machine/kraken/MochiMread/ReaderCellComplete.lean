import MochiMread.ReaderCellCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith

theorem cell_part_short_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (d : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,32,34] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 7)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d 0) 5 ⟨d,base⟩ := by
  have start : base ≠ stop := by simpa using outside 0 (by decide)
  refine runsWith_reader_scalar_step executor start (by simpa using reader_cell_scalar_fetch_0 base code) ?_
  simp_mmap_at
  simp [sizeWord,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (reader_cell_scalar_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 8 (by decide)) (reader_cell_scalar_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-7#64=0#64 ↔ size.toNat=7 := by
    constructor
    · intro value
      have number := congrArg (fun word : BitVec 64 => (word+7#64).toNat) value
      simpa [BitVec.sub_add_cancel] using number
    · intro number
      have value : size.toBitVec=7#64 := BitVec.eq_of_toNat_eq number
      simp [value]
  split
  · simp only [Effects.All]
    refine runsWith_reader_scalar_step executor (outside 32 (by decide)) (reader_cell_scalar_fetch_32 base code) ?_
    simp_mmap_at
    intro auxiliaryFlag
    refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (reader_cell_scalar_fetch_34 base code) ?_
    simp_mmap_at
    simp [returnWord,Effects.All,runsWith,U8Result]
  · rename_i tooLarge
    rw [equal] at tooLarge
    omega

theorem cell_part_short_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,32,34] → base+.ofNat offset ≠ stop)
    (short : bytes.size ≤ 7)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 5 ⟨d,base⟩ := by
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt (show bytes.size < 2^64 by omega)]
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have completed := cell_part_short_returns_exec execute executor d base stop bytes.size.toUInt64 code outside count
    (by simpa only [sizeNat] using short) returnWord
  simpa only [reader_cell_short bytes d.regs.rsi.toNat short,
    show (0 : Nat).toUInt64=(0 : UInt64) by decide] using completed

theorem cell_part_long_bad_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (bad : (d.regs.rax.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d 0) 6 ⟨d,base+10⟩ := by
  refine runsWith_reader_scalar_step executor (outside 10 (by decide)) (reader_cell_scalar_fetch_10 base code) ?_
  simp_mmap_at
  simp only [cell_index_address]
  refine runsWith_reader_scalar_step executor (outside 18 (by decide)) (reader_cell_scalar_fetch_18 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 22 (by decide)) (reader_cell_scalar_fetch_22 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 25 (by decide)) (reader_cell_scalar_fetch_25 base code) ?_
  simp_mmap_at
  have branchBad : (18446744073709551608+d.regs.rax.toNat)%18446744073709551616 <
      (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
    simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using bad
  simp only [branchBad,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 32 (by decide)) (reader_cell_scalar_fetch_32 base code) ?_
  simp_mmap_at
  intro zeroFlag
  refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (reader_cell_scalar_fetch_34 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

theorem cell_part_long_good_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (d : MachineData) (base stop helperPC : Int64) (payload : UInt64) (value : Int)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (good : ¬ (d.regs.rax.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨d,base+10⟩ := by
  refine runsWith_reader_scalar_step executor (outside 10 (by decide)) (reader_cell_scalar_fetch_10 base code) ?_
  simp_mmap_at
  simp only [cell_index_address]
  refine runsWith_reader_scalar_step executor (outside 18 (by decide)) (reader_cell_scalar_fetch_18 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 22 (by decide)) (reader_cell_scalar_fetch_22 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 25 (by decide)) (reader_cell_scalar_fetch_25 base code) ?_
  simp_mmap_at
  have branchGood : ¬ (18446744073709551608+d.regs.rax.toNat)%18446744073709551616 <
      (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
    simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using good
  simp only [branchGood,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 27 (by decide)) (reader_cell_scalar_fetch_27 base code) ?_
  simp_mmap_at
  simp only [pointerWord,Effects.All]
  have jump : fetchFillScalar d.dmem (base+30)=some ⟨2,.branch none helperPC⟩ := by
    simpa only [←target] using reader_cell_scalar_fetch_30 base code
  refine runsWith_reader_scalar_step executor (outside 30 (by decide)) jump ?_
  simp_mmap_at
  apply reader_word_frame_exec execute executor d
  · constructor <;> rfl
  · exact helper
  · exact helperOutside
  · change Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value
    exact readable
  · change Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt
    exact returnWord

theorem cell_part_long_good_frame_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (before current : MachineData) (frame : WordFrame before current)
    (base stop helperPC : Int64) (payload : UInt64) (value : Int)
    (code : BytesAt current.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt current.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (good : ¬ (current.regs.rax.toBitVec-8#64).toNat < (current.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt current.dmem current.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt current.dmem (payload.toBitVec+(current.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result before (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨current,base+10⟩ := by
  have run : runsWith execute stop (U8Result current (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨current,base+10⟩ := by
    exact cell_part_long_good_returns_exec execute executor current base stop helperPC payload value
      code helper target outside helperOutside good pointerWord readable returnWord
  have completed := runsWith_post_mono (fun final returned => frame.result returned) run
  exact completed

theorem cell_part_valid_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (d : MachineData) (base stop helperPC : Int64) (payload size : UInt64) (value : Int)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (long : 8 ≤ size.toNat)
    (good : ¬ (size.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value))) 11 ⟨d,base⟩ := by
  have start : base ≠ stop := by simpa using outside 0 (by decide)
  refine runsWith_reader_scalar_step executor start (by simpa using reader_cell_scalar_fetch_0 base code) ?_
  simp_mmap_at
  simp [sizeWord,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (reader_cell_scalar_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 8 (by decide)) (reader_cell_scalar_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-7#64=0#64 ↔ size.toNat=7 := by
    constructor
    · intro word
      have number := congrArg (fun value : BitVec 64 => (value+7#64).toNat) word
      simpa [BitVec.sub_add_cancel] using number
    · intro number
      have word : size.toBitVec=7#64 := BitVec.eq_of_toNat_eq number
      simp [word]
  split
  · rename_i tooSmall
    rw [equal] at tooSmall
    omega
  · simp only [Effects.All]
    apply cell_part_long_good_frame_returns_exec execute executor d (helperPC := helperPC) (payload := payload) (value := value)
    · constructor <;> rfl
    · exact code
    · exact helper
    · exact target
    · intro offset member
      apply outside offset
      simp at member ⊢
      omega
    · exact helperOutside
    · exact good
    · exact pointerWord
    · exact readable
    · exact returnWord

theorem cell_part_valid_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop helperPC : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (bounded : 16+8*d.regs.rsi.toNat+8 ≤ bytes.size)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 11 ⟨d,base⟩ := by
  have sizeBound : bytes.size < 2^64 := by
    have bound := mapped.lengthBound
    omega
  have guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8 := by omega
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt sizeBound]
  have longWord : 8 ≤ bytes.size.toUInt64.toNat := by rw [sizeNat]; omega
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have good : ¬ (bytes.size.toUInt64.toBitVec-8#64).toNat <
      (d.regs.rsi.toBitVec*8#64+16#64).toNat := by
    rw [cell_part_forward_guard _ _ longWord guard,sizeNat]
    exact bounded
  have position : d.regs.rsi.toBitVec*8#64+16#64=BitVec.ofNat 64 (16+8*d.regs.rsi.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [cell_position_no_wrap _ guard,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have word : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=
      some (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int) := by
    rw [position]
    exact mapped.load_word _ bounded
  have completed := cell_part_valid_returns_exec execute executor d base stop helperPC payload bytes.size.toUInt64
    (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat)) code helper target outside helperOutside
    count longWord good mapped.pointerWord word returnWord
  have encoded : UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int))=
      (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat)).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int)=
      BitVec.ofNat 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat))
    rw [BitVec.ofInt_natCast]
  simpa only [reader_cell_in_bounds bytes d.regs.rsi.toNat sizeBound bounded,encoded] using completed

theorem cell_part_past_returns_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (d : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (long : 8 ≤ size.toNat)
    (bad : (size.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d 0) 9 ⟨d,base⟩ := by
  have start : base ≠ stop := by simpa using outside 0 (by decide)
  refine runsWith_reader_scalar_step executor start (by simpa using reader_cell_scalar_fetch_0 base code) ?_
  simp_mmap_at
  simp [sizeWord,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (reader_cell_scalar_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 8 (by decide)) (reader_cell_scalar_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-7#64=0#64 ↔ size.toNat=7 := by
    constructor
    · intro value
      have number := congrArg (fun word : BitVec 64 => (word+7#64).toNat) value
      simpa [BitVec.sub_add_cancel] using number
    · intro number
      have value : size.toBitVec=7#64 := BitVec.eq_of_toNat_eq number
      simp [value]
  split
  · rename_i tooSmall
    rw [equal] at tooSmall
    omega
  · simp only [Effects.All]
    refine runsWith_reader_scalar_step executor (outside 10 (by decide)) (reader_cell_scalar_fetch_10 base code) ?_
    simp_mmap_at
    simp only [cell_index_address]
    refine runsWith_reader_scalar_step executor (outside 18 (by decide)) (reader_cell_scalar_fetch_18 base code) ?_
    simp_mmap_at
    refine runsWith_reader_scalar_step executor (outside 22 (by decide)) (reader_cell_scalar_fetch_22 base code) ?_
    simp_mmap_at
    refine runsWith_reader_scalar_step executor (outside 25 (by decide)) (reader_cell_scalar_fetch_25 base code) ?_
    simp_mmap_at
    have branchBad : (18446744073709551608+size.toNat)%18446744073709551616 <
        (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
      simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using bad
    simp only [branchBad,↓reduceIte,Effects.All]
    refine runsWith_reader_scalar_step executor (outside 32 (by decide)) (reader_cell_scalar_fetch_32 base code) ?_
    simp_mmap_at
    intro zeroFlag
    refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (reader_cell_scalar_fetch_34 base code) ?_
    simp_mmap_at
    simp [returnWord,Effects.All,runsWith,U8Result]

theorem cell_part_past_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (long : 8 ≤ bytes.size)
    (guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8)
    (past : bytes.size < 16+8*d.regs.rsi.toNat+8)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 9 ⟨d,base⟩ := by
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt (show bytes.size < 2^64 by omega)]
  have longWord : 8 ≤ bytes.size.toUInt64.toNat := by simpa only [sizeNat] using long
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have bad : (bytes.size.toUInt64.toBitVec-8#64).toNat <
      (d.regs.rsi.toBitVec*8#64+16#64).toNat := by
    rw [cell_size_sub_no_wrap _ longWord,cell_position_no_wrap _ guard,sizeNat]
    omega
  have completed := cell_part_past_returns_exec execute executor d base stop bytes.size.toUInt64 code outside count longWord bad returnWord
  simpa only [reader_cell_past_end bytes d.regs.rsi.toNat past,
    show (0 : Nat).toUInt64=(0 : UInt64) by decide] using completed

theorem cell_part_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop helperPC : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30,32,34] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 11 ⟨d,base⟩ := by
  by_cases short : bytes.size ≤ 7
  · have completed := cell_part_short_refines_exec execute executor bytes d payload mapped base stop code (by
      intro offset member
      apply outside offset
      simp at member ⊢
      omega) short returnWord
    have execution : runsWith execute stop
        (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 5 ⟨d,base⟩ := by
      exact completed
    exact runsWith_fuel_mono (m := 11) (by decide) execution
  · by_cases bounded : 16+8*d.regs.rsi.toNat+8 ≤ bytes.size
    · exact cell_part_valid_refines_exec execute executor bytes d payload mapped base stop helperPC code helper target (by
        intro offset member
        apply outside offset
        simp at member ⊢
        omega) helperOutside bounded returnWord
    · have completed := cell_part_past_refines_exec execute executor bytes d payload mapped base stop code (by
        intro offset member
        apply outside offset
        simp at member ⊢
        omega) (by omega) guard (by omega) returnWord
      have execution : runsWith execute stop
          (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 9 ⟨d,base⟩ := by
        exact completed
      exact runsWith_fuel_mono (m := 11) (by decide) execution

end Mochi.Machine.Mread
