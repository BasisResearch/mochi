import MochiMread.TextEscapedWords

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

/-- The original32-bit TEST and JNZ select the exact Bool returned by span_of. -/
theorem text_escaped_flag_exec (data : MachineData) (base stop : Int64) (flag : Bool)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+406≠stop ∧ base+408≠stop)
    (value : data.regs.rax=flag.toNat.toUInt64)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if flag then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+2) ⟨data,base+406⟩ := by
  refine runsWith_reader_scalar_step text_scalar_executor outside.1 (text_fill_fetch_406 _ base code) ?_
  simp_mmap_at
  intro auxiliary
  refine runsWith_reader_scalar_step text_scalar_executor outside.2 (text_fill_fetch_408 _ base code) ?_
  simp_mmap_at
  cases flag <;>
    simp only [value,Bool.toNat_false,Bool.toNat_true,show Nat.toUInt64 0=(0 : UInt64) by rfl,
      show Nat.toUInt64 1=(1 : UInt64) by rfl] at resume ⊢
  all_goals
    simp only [show (0 : UInt64).toBitVec=0#64 by rfl,show (1 : UInt64).toBitVec=1#64 by rfl,
      BitVec.and_self,show (0#64).take 32=0#32 by rfl,show (1#64).take 32=1#32 by rfl,
      show (0#32==0#32)=true by rfl,show (1#32==0#32)=false by rfl,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Effects.All,
      show Int64.ofNat 6=(6 : Int64) by rfl,Int64.add_assoc,
      show (408+6 : Int64)=414 by rfl,show Int64.ofInt 62=(62 : Int64) by rfl]
    apply resume
    all_goals rfl

/-- All four native post-call instructions recover the stored span and dispatch to its encoding body. -/
theorem text_escaped_dispatch_exec (data : MachineData) (base stop : Int64)
    (offset length : UInt64) (flag : Bool) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ position : Nat, position∈[397,402,406,408] → base+Int64.ofNat position≠stop)
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthWord : Mem.loadInt data.dmem (data.regs.rsp+8).toBitVec 8=some (length.toNat : Int))
    (value : data.regs.rax=flag.toNat.toUInt64)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := length,rdx := offset} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+(if flag then 62 else 414)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+4) ⟨data,base+397⟩ := by
  refine text_escaped_words_exec data base stop offset length (fuel+2) post code
    ⟨outside 397 (by decide),outside 402 (by decide)⟩ offsetWord lengthWord ?_
  intro loaded memory vectors registers
  have loadedCode : BytesAt loaded.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have loadedValue : loaded.regs.rax=flag.toNat.toUInt64 := by simpa only [registers] using value
  refine text_escaped_flag_exec loaded base stop flag fuel post loadedCode
    ⟨outside 406 (by decide),outside 408 (by decide)⟩ loadedValue ?_
  intro current currentMemory currentVectors currentRegisters
  exact resume current (currentMemory.trans memory) (currentVectors.trans vectors)
    (currentRegisters.trans registers)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_flag_exec
#print axioms Mochi.Machine.Mread.text_escaped_dispatch_exec
