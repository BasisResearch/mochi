import MochiMread.RowsComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] runsWith

/-- The real word load and return execute in every compatible reader ISA. -/
theorem reader_word_returns_exec (execute : MachineState → Effects) (executor : ReaderScalarExecutor execute)
    (data : MachineData) (base stop : Int64) (value : Int)
    (code : BytesAt data.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data (UInt64.ofBitVec (BitVec.ofInt 64 value))) 2 ⟨data,base⟩ := by
  refine rows_word_continue_encoded_exec execute executor data base stop stop value stop.toInt 0
    (U8Result data (UInt64.ofBitVec (BitVec.ofInt 64 value))) code outside readable returnWord ?_ ?_
  · change BitVec.ofInt 64 stop.toBitVec.toInt=stop.toBitVec
    exact BitVec.ofInt_toInt
  · intro current memory vectors registers
    simp [runsWith,U8Result,memory,vectors,registers]

theorem reader_word_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (bytes : ByteArray) (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (bounded : d.regs.rsi.toNat+8 ≤ bytes.size)
    (readable : ∀ index, index < 8 →
      Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec+BitVec.ofNat 64 index) 1=
        some ((bytes[d.regs.rsi.toNat+index]?.getD 0).toNat : Int))
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result d (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64) 2 ⟨d,base⟩ := by
  have window := load_int_of_byte_reads d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec)
    (byteWindow (fun index => bytes[index]?.getD 0) d.regs.rsi.toNat 8) (by
      intro index member
      have small : index < 8 := by simpa [byteWindow] using member
      simpa [byteWindow,small] using readable index small)
  have count : (byteWindow (fun index => bytes[index]?.getD 0) d.regs.rsi.toNat 8).length=8 := by
    simp [byteWindow]
  rw [count,ofBytes_leNat,byteWindow_extract bytes d.regs.rsi.toNat 8 bounded] at window
  have value : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec) 8=
      some (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int) := by
    simpa only [Mochi.Disk.rdU64,ite_eq_left bounded] using window
  have encoded : UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int))=
      (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int)=
      BitVec.ofNat 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat)
    rw [BitVec.ofInt_natCast]
  simpa only [encoded] using
    reader_word_returns_exec execute executor d base stop (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat) code outside value returnWord


/-- Volatile-register preparation retains the original caller's word-read frame. -/
theorem reader_word_frame_exec (execute : MachineState → Effects) (executor : ReaderScalarExecutor execute)
    (before current : MachineData) (frame : WordFrame before current) (base stop : Int64) (value : Int)
    (code : BytesAt current.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (readable : Mem.loadInt current.dmem (current.regs.rdi.toBitVec+current.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result before (UInt64.ofBitVec (BitVec.ofInt 64 value))) 2 ⟨current,base⟩ := by
  exact runsWith_post_mono (fun final returned => frame.result returned)
    (reader_word_returns_exec execute executor current base stop value code outside readable returnWord)

end Mochi.Machine.Mread
