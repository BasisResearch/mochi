import MochiMread.FlushR8Tail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The established flush contract with its physically preserved R8 value on return. -/
def FlushR8Result (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (initial : OutputWorld) (payload : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  FlushResult owned caller base stop initial payload final ∧
    (final.world.status=none → final.cpu.data.regs.r8=caller.regs.r8)

theorem FlushR8Result.refines {owned : BitVec 64 → Prop} {caller : MachineData} {base stop : Int64}
    {initial : OutputWorld} {payload : ByteArray} {final : WorldState ProcessWorld}
    (result : FlushR8Result owned caller base stop initial payload final) :
    FlushResult owned caller base stop initial payload final := result.1

theorem flush_r8_failure_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (fits : sent ≤ payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (FlushR8Result owned caller base stop initial payload)
      ⟨⟨data,base+45⟩,⟨output,none⟩⟩ := by
  have rejected := flush_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 65 (by decide))
  apply eventually_weaken outputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  refine ⟨Or.inr ?_,?_⟩
  · refine ⟨status,?_,sent,fits,?_⟩
    · rw [sameOutput]
      exact stderr
    · rw [sameOutput]
      exact stdout
  · intro live
    have impossible : some 3=none := status.symm.trans live
    cases impossible

/-- A final positive write runs every remaining instruction and establishes the caller/output result. -/

theorem flush_r8_finish_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data) (sameR8 : data.regs.r8=caller.regs.r8)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (FlushR8Result owned caller base stop initial payload)
      ⟨⟨data,base+45⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec flushBytes := by simpa only [frame.memory] using resources.code
  have stack : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [frame.stack] using resources.stackOwned
  have count : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some (payload.size : Int) := by
    simpa only [frame.memory] using resources.countWord
  have returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [frame.memory,frame.stack] using resources.returnWord
  have completed := flush_final_response_r8_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned
    data base stop (payload.size : Int) code resources.codeOwned stack resources.disjoint (by
      intro offset member
      apply resources.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) positive signed allWritten count returnWord
  have reached := runsWith_output_world stop _ 7 ⟨data,base+45⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken outputMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨returned,r8⟩,sameWorld⟩
  have result := flush_return_frame owned caller data base data.regs.rax final.cpu frame returned resources.disjoint
  refine ⟨Or.inl ?_,fun _ => r8.trans sameR8⟩
  refine ⟨position,?_,?_,?_,⟨data.regs.rax.toUInt8,result.1⟩,result.2.1,result.2.2⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr

end Mochi.Machine.Mread
