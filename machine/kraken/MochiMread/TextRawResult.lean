import MochiMread.TextSliceReturnTransport

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Native raw text returns its original caller with represented pending output, or exits after an exact output prefix. -/
def TextRawResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (tables : Mochi.Disk.R2.Read.T) (offset length : Nat) (initial : OutputWorld) (pending : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (∃ remaining : ByteArray, ∃ touched : Nat, remaining.size≤65536 ∧ touched≤262143 ∧
    final.cpu.pc=stop ∧ final.world.status=none ∧
    BufferedSliceReturn retained data base remaining touched final.cpu ∧
    (Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat).run (initial.stdout++pending)=
      (Except.ok (),final.world.output.stdout++remaining) ∧ final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤(pending++tables.obj.extract offset (offset+length)).size ∧
      final.world.output.stdout.toList=initial.stdout.toList++
        (pending++tables.obj.extract offset (offset+length)).toList.take sent)

theorem text_raw_advised_result {retained : BitVec 64 → Prop} {data current : MachineData}
    {base stop : Int64} {tables : Mochi.Disk.R2.Read.T} {offset length : Nat}
    {initial : OutputWorld} {pending : ByteArray} {counter : UInt64} {final : WorldState ProcessWorld}
    (frame : StringFrame retained data current)
    (offsetEq : current.regs.rdx.toNat=offset) (lengthEq : current.regs.rcx.toNat=length)
    (logical : Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.putSlice tables.obj offset length)
    (result : AdvisedBoundedSliceResult retained current base stop tables.obj pending counter initial final) :
    TextRawResult retained data base stop tables offset length initial pending final := by
  rcases result with success | failed
  · obtain ⟨remaining,bounded,position,live,returned,action,stderr⟩ := success
    refine Or.inl ⟨remaining,_,bounded,?_,position,live,returned.originalCaller frame,?_,stderr⟩
    · split <;> omega
    · rw [logical]
      simpa only [offsetEq,lengthEq] using action
  · exact Or.inr (by simpa only [offsetEq,lengthEq] using failed)

theorem text_raw_chunks_result {retained : BitVec 64 → Prop} {data current : MachineData}
    {base stop : Int64} {tables : Mochi.Disk.R2.Read.T} {offset length : Nat}
    {initial : OutputWorld} {pending : ByteArray} {final : WorldState ProcessWorld}
    (frame : StringFrame retained data current)
    (offsetEq : current.regs.rdx.toNat=offset) (lengthEq : current.regs.rcx.toNat=length)
    (logical : Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.putSlice tables.obj offset length)
    (result : ChunkOriginalSliceResult retained current base stop tables.obj pending initial final) :
    TextRawResult retained data base stop tables offset length initial pending final := by
  rcases result with success | failed
  · obtain ⟨counter,bounded,position,live,returned,action,stderr⟩ := success
    refine Or.inl ⟨ByteArray.empty,counter.toNat,(by decide),bounded,position,live,
      returned.originalCaller frame,?_,stderr⟩
    rw [logical]
    simpa only [offsetEq,lengthEq,ByteArray.append_empty] using action
  · exact Or.inr (by simpa only [offsetEq,lengthEq] using failed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_raw_advised_result
#print axioms Mochi.Machine.Mread.text_raw_chunks_result
