import MochiMread.BufferedAdvicePartialStart

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The first actual copy and count store fill the physical buffer and advance the original source into the inline flush. -/
structure PutSliceAdvisedFirstFilled (owned : BitVec 64 → Prop) (data entered before copied current : MachineData)
    (base : Int64) (counter : UInt64) (bytes pending : ByteArray) (initial : OutputWorld) : Prop where
  start : PutSliceAdvisedPartialStart data entered before base counter pending initial
  frame : ∀ address, PutSliceFillingOwned owned data base pending.size address →
    copied.dmem.get? address=before.dmem.get? address
  copiedVectors : copied.zmms=before.zmms
  registers : copied.regs={before.regs with
    rax := UInt64.ofNat (65536-pending.size),
    rcx := UInt64.ofNat (65536-pending.size),
    rsi := copied.regs.rsi,
    rdi := UInt64.ofBitVec ((base+2119808).toBitVec+before.regs.rdx.toBitVec),
    r10 := UInt64.ofBitVec (base+2119808).toBitVec}
  selected : ∀ index, index<65536-pending.size → Mem.loadInt copied.dmem
    ((base+2119808).toBitVec+before.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=
      some (((bytes.extract data.regs.rdx.toNat
        (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList[index]!).toNat : Int)
  memory : current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8 (65536#64).toInt
  vectors : current.zmms=before.zmms
  finalRegisters : current.regs={copied.regs with
    rdx := 65536,
    r9 := before.regs.r9-UInt64.ofNat (65536-pending.size),
    r8 := UInt64.ofNat (65536-pending.size)+before.regs.r8}

/-- Original RAM and mapped byte bounds establish the complete first native copy and its actual full-buffer flush checkpoint. -/
theorem PutSliceAdvisedPartialStart.filling_exec {retained owned data entered before base stop bytes pending counter initial}
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSliceAdvisedPartialStart data entered before base counter pending initial)
    (short : pending.size<65536) (overflow : 65536-pending.size<data.regs.rcx.toNat) :
    runsWith (optionalCpuEngine errorCpu) (base+392)
      (fun state => ∃ copied, PutSliceAdvisedFirstFilled owned data entered before copied state.data base counter bytes pending initial)
      (16+5*(65536-pending.size)) ⟨before,base+280⟩ := by
  have pendingWord : before.regs.rdx=UInt64.ofNat pending.size := by rw [start.registers]
  have pendingNat : before.regs.rdx.toNat=pending.size := by rw [pendingWord,inputs.pending_word]
  have length : before.regs.r9=data.regs.rcx := by simpa only [start.registers] using start.entered.length
  let selected := bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)
  have selectedSize : selected.size=data.regs.rcx.toNat :=
    put_slice_extract_size _ _ _ inputs.lengthAdmitted inputs.offsetAdmitted
  have code := bytesAt_frame (start.original_frame inputs) inputs.codeOwned inputs.code
  have count : Mem.loadInt before.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
    rw [loadInt_frame _ 8 (start.original_frame inputs) inputs.countOwned]
    exact inputs.countWord
  suffices native : runsWith (optionalCpuEngine errorCpu) (base+392)
      (fun state => ∃ copied, PutSliceAdvisedFirstFilled owned data entered before copied state.data base counter bytes pending initial)
      (16+5*(65536-before.regs.rdx.toNat)) ⟨before,base+280⟩ by
    simpa only [pendingNat] using native
  apply put_slice_filling_body_exec (optionalCpuEngine errorCpu) error_scalar_executor
    (PutSliceFillingOwned owned data base pending.size) before base (base+392) (pending.size : Int)
    (fun index => selected.toList[index]!) 0 _ code
    (fun index bounded => Or.inl (Or.inl (Or.inl (inputs.codeOwned index bounded))))
    (by
      intro index bounded
      exact Or.inl (Or.inl (Or.inl (start.source_owned inputs index (by rw [length]; rw [pendingNat] at bounded; omega)))))
    (fun index bounded => Or.inl (Or.inl (Or.inl (inputs.countOwned index bounded))))
    (by simpa only [pendingWord,inputs.pending_word] using inputs.filling_disjoint)
    (by
      intro offset member
      have bounded : offset<392 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 392 (by omega) (by decide) (by omega))
    count (by rw [pendingNat]; exact short) (by rw [pendingNat,length]; exact overflow)
    (by
      intro index bounded
      exact put_slice_source_load before.dmem before.regs.r8.toBitVec selected.toList (start.source_bytes inputs)
        index (by rw [Mochi.Impl.BA.length_toList,selectedSize]; rw [pendingNat] at bounded; omega))
    (by
      intro index bounded
      rw [pendingNat] at bounded
      have inside : pending.size+index<65536 := by omega
      obtain ⟨byte,loaded⟩ := inputs.bufferMapped (pending.size+index) inside
      refine ⟨(byte.toNat : Int),?_⟩
      have position : (base+2119808).toBitVec+before.regs.rdx.toBitVec+BitVec.ofNat 64 index=
          (base+2119808).toBitVec+BitVec.ofNat 64 (pending.size+index) := by
        rw [pendingWord]
        change (base+2119808).toBitVec+BitVec.ofNat 64 pending.size+BitVec.ofNat 64 index=_
        rw [BitVec.ofNat_add,BitVec.add_assoc]
      rw [position,Mem.loadInt_one,start.memory,
        start.entered.buffer_frame inputs.bufferSeparate (pending.size+index) inside,loaded]
      rfl)
  intro copied current frame copiedVectors registers copiedBytes memory vectors finalRegisters
  apply runsWith_stop (optionalCpuEngine errorCpu) (base+392)
    (fun state => ∃ copied, PutSliceAdvisedFirstFilled owned data entered before copied state.data base counter bytes pending initial)
    0 ⟨current,base+392⟩ rfl
  refine ⟨copied,start,frame,copiedVectors,?_,?_,memory,vectors,?_⟩
  · simpa only [pendingNat] using registers
  · simpa only [pendingNat,selected] using copiedBytes
  · simpa only [pendingNat] using finalRegisters

end Mochi.Machine.Mread
