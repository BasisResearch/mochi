import MochiMread.TextBitBranch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The two original saves followed by the16-byte native scratch allocation. -/
def textPrologueData (data : MachineData) : MachineData :=
  let saved := pushedData (pushedData data .rbp) .rbx
  {saved with regs := {saved.regs with rsp := saved.regs.rsp-16}}

theorem text_prologue_registers (data : MachineData) :
    (textPrologueData data).regs={data.regs with rsp := data.regs.rsp-8-8-16} := rfl

theorem text_prologue_vectors (data : MachineData) :
    (textPrologueData data).zmms=data.zmms := rfl

theorem text_prologue_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textPrologueData data).dmem.get? address=data.dmem.get? address := by
  have first := pushedData_protected owned data .rbp (by
    intro address member index inside
    exact separate address member 8 (by decide) index inside)
  have second := pushedData_protected owned (pushedData data .rbp) .rbx (by
    intro address member index inside
    simpa only [pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl] using separate address member 16 (by decide) index inside)
  intro address member
  exact (second address member).trans (first address member)

/-- The real three-instruction entry establishes the physical caller saves and scratch pointer. -/
theorem text_prologue_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (outside : base≠stop ∧ base+1≠stop ∧ base+2≠stop)
    (resume : ∀ current : MachineData, current.dmem=(textPrologueData data).dmem →
      current.zmms=data.zmms → current.regs=(textPrologueData data).regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+6⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base⟩ := by
  let first := pushedData data .rbp
  let second := pushedData first .rbx
  have firstFrame := pushedData_protected owned data .rbp (by
    intro address member index inside
    exact separate address member 8 (by decide) index inside)
  have secondFrame := pushedData_protected owned first .rbx (by
    intro address member index inside
    simpa only [first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl] using separate address member 16 (by decide) index inside)
  have firstCode := bytesAt_frame firstFrame codeOwned code
  have secondCode := bytesAt_frame secondFrame codeOwned firstCode
  have firstSlots := put_slice_push_stack_words data .rbp 1 (by decide) slots
  obtain ⟨old0,slot0⟩ := slots 0 (by decide)
  obtain ⟨old1,slot1⟩ := firstSlots 0 (by decide)
  have subtract : runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨second,base+2⟩ := by
    refine runsWith_reader_scalar_step text_scalar_executor outside.2.2
      (text_fill_fetch_2 second.dmem base secondCode) ?_
    simp_mmap_at
    simp only [Effects.All,show Int64.ofNat 4=(4 : Int64) by rfl,
      Int64.add_assoc,show (2+4 : Int64)=6 by rfl]
    apply resume
    all_goals rfl
  have firstEngine : optionalCpuEngine textCpu ⟨first,base+1⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨first,base+1⟩ := by
    rw [text_stack_cpu_1 first base firstCode]
    simp only [stepWith,text_native_error_fetch_1 first.dmem base firstCode]
  have secondRun := push_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar)
    first (base+1) stop 1 (fuel+1) .rbx old1 post firstEngine outside.2.1
    (text_native_error_fetch_1 first.dmem base firstCode) slot1 (by
      simpa only [show Int64.ofNat 1=(1 : Int64) by rfl,Int64.add_assoc,
        show (1+1 : Int64)=2 by rfl] using subtract)
  have firstEngine : optionalCpuEngine textCpu ⟨data,base⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base⟩ := by
    simpa only [Int64.add_zero] using
      (show optionalCpuEngine textCpu ⟨data,base+0⟩=
          stepWith (fetchWith decodeErrorScalar) ⟨data,base+0⟩ from by
        rw [text_stack_cpu_0 data base code]
        simp only [stepWith,text_native_error_fetch_0 data.dmem base code])
  exact push_continue (optionalCpuEngine textCpu) (fetchWith decodeErrorScalar)
    data base stop 1 (fuel+2) .rbp old0 post firstEngine outside.1
    (by simpa only [Int64.add_zero] using text_native_error_fetch_0 data.dmem base code)
    slot0 (by simpa only [show Int64.ofNat 1=(1 : Int64) by rfl] using secondRun)

end Mochi.Machine.Mread
