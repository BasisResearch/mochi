import MochiMread.ErrorStringToByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Exact requested diagnostic output or the exact prefix emitted before an I/O failure. -/
def ErrorTextWriteResult (caller : MachineData) (initial : OutputWorld) (text : List UInt8)
    (final : WorldState ProcessWorld) : Prop :=
  (final.world.status=some (die3ExitStatus caller) ∧ final.world.output.stdout=initial.stdout ∧
    final.world.output.stderr.toList=initial.stderr.toList++(text++[10])) ∨
  (final.world.status=some 3 ∧ final.world.output.stdout=initial.stdout ∧
    ∃ sent, sent≤text.length+1 ∧ final.world.output.stderr.toList=
      initial.stderr.toList++(text++[10]).take sent)

/-- The text-level contract equals the established exact physical-buffer contract. -/
theorem error_text_write_result (caller : MachineData) (initial : OutputWorld)
    (text : List UInt8) (payload : ByteArray) (represented : payload.toList=text)
    (final : WorldState ProcessWorld) :
    ErrorWriteResult caller initial (payload.push 10) final ↔
      ErrorTextWriteResult caller initial text final := by
  have size : payload.size=text.length := by
    have lengths := congrArg List.length represented
    simpa only [Mochi.Impl.BA.length_toList] using lengths
  simp only [ErrorWriteResult,ErrorTextWriteResult,Mochi.Impl.BA.toList_push,represented,
    ByteArray.size_push,size]

/-- Initial physical string resources and the following newline/write helper resources. -/
structure ErrorStringWriteInputs (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (text : List UInt8) extends ErrorStringInputs owned data base text : Prop where
  codeOwned : ∀ i, i<readerDie3Bytes.length → owned (base.toBitVec+BitVec.ofNat 64 i)
  byteHelper : BytesAt data.dmem (base+Int64.ofInt (-128)).toBitVec putCharBytes
  byteHelperOwned : ∀ i, i<putCharBytes.length →
    owned ((base+Int64.ofInt (-128)).toBitVec+BitVec.ofNat 64 i)
  nonzero : ∀ byte, byte ∈ text → byte≠0
  short : text.length<65536
  second : data.regs.r12=0
  third : data.regs.rbx=0
  byteReturnNonnegative : (base+64).toInt=((base+64).toBitVec.toNat : Int)
  byteOutside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] →
    (base+Int64.ofInt (-128))+Int64.ofNat offset≠base+64
  writeAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [109,131,148] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

end Mochi.Machine.Mread
