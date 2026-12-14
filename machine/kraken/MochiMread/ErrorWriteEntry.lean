import MochiMread.ErrorWriteLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual RIP-relative load reads the native pending diagnostic count. -/
theorem die3_count_load_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+64≠stop)
    (word : Mem.loadInt data.dmem (base+2121056).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := value} →
      runsWith execute stop post fuel ⟨current,base+71⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+64⟩ := by
  refine runsWith_reader_scalar_step executor outside (die3_scalar_fetch_64 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+64#64+7#64+2120985#64=(base+2121056).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121056 : Int64).toBitVec=2121056#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- Every nonempty diagnostic prepares its real stderr pointer, descriptor and syscall. -/
theorem die3_output_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [64,71,74,76,83,88,104] → base+Int64.ofNat offset≠stop)
    (word : Mem.loadInt data.dmem (base+2121056).toBitVec 8=some (length.toNat : Int))
    (positive : 0<length.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := length
        rsi := UInt64.ofBitVec (base+2121088).toBitVec
        rdi := 2
        rax := 1} → runsWith execute stop post fuel ⟨current,base+109⟩) :
    runsWith execute stop post (fuel+7) ⟨data,base+64⟩ := by
  have nonzero : length.toBitVec≠0#64 := by
    intro equal
    have number := congrArg BitVec.toNat equal
    change length.toNat=0 at number
    omega
  refine die3_count_load_exec execute executor data base stop length (fuel+6) post code
    (outside 64 (by decide)) word ?_
  intro counted memory vectors registers
  refine runsWith_reader_scalar_step executor (outside 71 (by decide))
    (die3_scalar_fetch_71 counted.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 74 (by decide))
    (die3_scalar_fetch_74 counted.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  simp only [registers,nonzero,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 76 (by decide))
    (die3_scalar_fetch_76 counted.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 83 (by decide))
    (die3_scalar_fetch_83 counted.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 88 (by decide))
    (die3_scalar_fetch_88 counted.dmem base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  refine die3_write_number_exec execute executor _ base stop fuel post
    (by simpa only [memory] using code) (outside 104 (by decide)) ?_
  intro current sameMemory sameVectors sameRegisters
  apply resume
  · exact sameMemory.trans memory
  · exact sameVectors.trans vectors
  · have address : base.toBitVec+76#64+7#64+2121005#64=(base+2121088).toBitVec := by
      simp only [Int64.toBitVec_add,show (2121088 : Int64).toBitVec=2121088#64 by rfl,BitVec.add_assoc]
      rfl
    have pointer : base.toUInt64+76+7+2121005=UInt64.ofBitVec (base+2121088).toBitVec := by
      apply UInt64.toBitVec_inj.mp
      exact address
    rw [sameRegisters]
    simp only [pointer]

end Mochi.Machine.Mread
