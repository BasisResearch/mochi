import MochiMread.SyscallMachine

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Distinct bounded offsets remain distinct at every machine-word base. -/
theorem relative_pc_ne (base : Int64) (first second : Nat)
    (firstBound : first < 2^64) (secondBound : second < 2^64) (different : first ≠ second) :
    base+Int64.ofNat first ≠ base+Int64.ofNat second := by
  intro equal
  have bits := congrArg Int64.toBitVec equal
  simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] at bits
  have offsets := (BitVec.add_right_inj base.toBitVec).mp bits
  have numbers := congrArg BitVec.toNat offsets
  change first%2^64=second%2^64 at numbers
  rw [Nat.mod_eq_of_lt firstBound,Nat.mod_eq_of_lt secondBound] at numbers
  exact different numbers

/-- The four real failure-preparation instructions and actual exit syscall terminate with status3. -/
theorem flush_exit_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+65⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually outputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+50⟩,world⟩ := by
  let preparedPost := fun state : MachineState =>
    state.data.dmem=data.dmem ∧ state.data.regs.rax=231 ∧ state.data.regs.rdi=3
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+65) preparedPost 4 ⟨data,base+50⟩ := by
    apply flush_exit_prepare_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+65) 0 preparedPost code (by
        intro offset member
        have small : offset < 65 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 65 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,by rw [registers],by rw [registers]⟩
  have reached := runsWith_output_world (base+65) preparedPost 4 ⟨data,base+50⟩ world live prepared
  apply eventually_trans outputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,facts,sameWorld⟩
  change pc=base+65 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem ∧ current.regs.rax=231 ∧ current.regs.rdi=3 at facts
  obtain ⟨memory,number,status⟩ := facts
  have currentCode : BytesAt current.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  refine .step _ _ (output_exit_three_step current base world live currentCode number status (admission current)) ?_
  intro final result
  exact .done final result

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Every zero or negative write result follows the real guard and terminates with status3. -/
theorem flush_bad_response_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (admission : ∀ current : MachineData, ∃ input : Input OutputWorld,
      input.state=⟨current,base+65⟩ ∧ input.pending=world.output ∧ Admitted input) :
    Eventually outputMachine
      (fun final => final.world.status=some 3 ∧ final.world.output=world.output)
      ⟨⟨data,base+45⟩,world⟩ := by
  have classified : runsWith (optionalCpuEngine kernelCpu) (base+50)
      (fun state => state.data.dmem=data.dmem) 2 ⟨data,base+45⟩ := by
    apply flush_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
      data base (base+50) 0 _ code
      ⟨relative_pc_ne base 45 50 (by decide) (by decide) (by decide),
       relative_pc_ne base 48 50 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    simpa only [bad,↓reduceIte,runsWith] using memory
  have reached := runsWith_output_world (base+50) _ 2 ⟨data,base+45⟩ world live classified
  apply eventually_trans outputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,memory,sameWorld⟩
  change pc=base+50 at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  change current.dmem=data.dmem at memory
  have currentCode : BytesAt current.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  exact flush_exit_world current base world live currentCode admission

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- A zero-byte completed write retains both output streams. -/
theorem emit_empty (fd : Nat) (world : OutputWorld) (chunk : ByteArray)
    (empty : chunk.size=0) : emit fd world chunk=world := by
  have nil : chunk.toList=[] := by
    apply List.eq_nil_of_length_eq_zero
    simpa only [Mochi.Impl.BA.length_toList] using empty
  have appended (bytes : ByteArray) : bytes ++ chunk=bytes := by
    apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.mpr
    simp only [Mochi.Impl.BA.toList_append,nil,List.append_nil]
  unfold emit
  split <;> rw [appended]

/-- A positive signed kernel reply supplies the exact physical bytes and count that were written. -/
theorem linux_output_good_reply (input : Input OutputWorld) (state : MachineState) (world : OutputWorld)
    (transition : LinuxOutput input (.returned state world))
    (positive : 0 < state.data.regs.rax.toNat) (signed : state.data.regs.rax.toNat < 2^63) :
    ∃ fd chunk, (fd=1 ∨ fd=2) ∧ chunk.size=state.data.regs.rax.toNat ∧
      chunk.size ≤ input.state.data.regs.rdx.toNat ∧
      BytesAt input.state.data.dmem input.state.data.regs.rsi.toBitVec chunk.toList ∧
      world=emit fd input.pending chunk ∧
      ReturnFrame input.state.data (.success chunk.size) state.data ∧ state.pc=input.state.pc+2 := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    have valid : (Return.success chunk.size).Valid := by change chunk.size < 2^63; omega
    have amount := (return_range (.success chunk.size) valid).2.1
    refine ⟨fd,chunk,output,?_,count,bytes,rfl,⟨rcx,r11,flags,rfl⟩,rfl⟩
    change chunk.size=(Return.success chunk.size).word.toNat
    simpa only [Return.unsigned] using amount.symm
  | writeError errno rcx r11 flags number valid =>
    change (Return.error errno).word.toNat < 2^63 at signed
    rw [(return_range (.error errno) valid).2.1] at signed
    change 2^64-errno < 2^63 at signed
    omega

/-- Zero and negative write replies preserve the output accumulated before the call. -/
theorem linux_output_bad_reply (input : Input OutputWorld) (state : MachineState) (world : OutputWorld)
    (transition : LinuxOutput input (.returned state world))
    (bad : state.data.regs.rax.toNat=0 ∨ 2^63 ≤ state.data.regs.rax.toNat) :
    world=input.pending := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    have valid : (Return.success chunk.size).Valid := by change chunk.size < 2^63; omega
    have amount := (return_range (.success chunk.size) valid).2.1
    change (Return.success chunk.size).word.toNat=0 ∨ 2^63 ≤ (Return.success chunk.size).word.toNat at bad
    rw [amount] at bad
    change chunk.size=0 ∨ 2^63 ≤ chunk.size at bad
    have empty : chunk.size=0 := by omega
    exact emit_empty fd input.pending chunk empty
  | writeError errno rcx r11 flags number valid => rfl

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Complete buffered-output behavior, including a partial-output I/O failure. -/
def FlushResult (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (initial : OutputWorld) (payload : ByteArray) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧
    final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList ∧
    final.world.output.stderr=initial.stderr ∧
    (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧
    final.cpu.data.zmms=caller.zmms ∧
    Mem.loadInt final.cpu.data.dmem (base+2121888).toBitVec 8=some 0) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent ≤ payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- A native syscall return retains the existing complete saved-register frame. -/
theorem syscall_word_frame (caller before after : MachineData) (result : Return)
    (frame : WordFrame caller before) (returned : ReturnFrame before result after) :
    WordFrame caller after := by
  obtain ⟨rcx,r11,flags,rfl⟩ := returned
  obtain ⟨memory,vectors,stack,rbx,rbp,r12,r13,r14,r15⟩ := frame
  exact ⟨memory,vectors,stack,rbx,rbp,r12,r13,r14,r15⟩

/-- The final counter store and native return establish the original caller's void-return contract. -/
theorem flush_return_frame (owned : BitVec 64 → Prop) (caller current : MachineData)
    (base : Int64) (value : UInt64) (state : MachineState)
    (frame : WordFrame caller current)
    (result : U8Result
      {current with dmem := Mem.storeInt current.dmem (base+2121888).toBitVec 8 0} value state)
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index) :
    ByteReturn owned caller value.toUInt8 state ∧ state.data.zmms=caller.zmms ∧
      Mem.loadInt state.data.dmem (base+2121888).toBitVec 8=some 0 := by
  have byte := ByteReturn.ofWord owned result
  have kept : ∀ address, owned address →
      (Mem.storeInt current.dmem (base+2121888).toBitVec 8 0).get? address=caller.dmem.get? address := by
    intro address member
    rw [frame.memory]
    exact Mem.get?_storeInt_of_ne caller.dmem (base+2121888).toBitVec address 8 0 (disjoint address member)
  refine ⟨⟨byte.value,?_,?_,byte.rbx.trans frame.rbx,byte.rbp.trans frame.rbp,
    byte.r12.trans frame.r12,byte.r13.trans frame.r13,byte.r14.trans frame.r14,byte.r15.trans frame.r15⟩,
    result.2.2.1.trans frame.vectors,?_⟩
  · intro address member
    exact (byte.memory address member).trans (kept address member)
  · simpa only [frame.stack] using byte.stack
  · rw [result.2.1]
    have stored := load_stored_u64 current.dmem (base+2121888).toBitVec 0#64
    change Mem.loadInt (Mem.storeInt current.dmem (base+2121888).toBitVec 8 0)
      (base+2121888).toBitVec 8=some (0 : Int) at stored
    exact stored

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- Stable code, buffer, return resources and admitted syscall entries for one flush call. -/
structure FlushResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (payload : ByteArray) : Prop where
  code : BytesAt caller.dmem base.toBitVec flushBytes
  payloadRead : BytesAt caller.dmem (base+2121920).toBitVec payload.toList
  limit : payload.size ≤ 65536
  codeOwned : ∀ index, index < flushBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  disjoint : ∀ address, owned address → ∀ index, index < 8 →
    address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index
  countWord : Mem.loadInt caller.dmem (base+2121888).toBitVec 8=some (payload.size : Int)
  returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset < 84 → base+Int64.ofNat offset ≠ stop
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [43,65] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The exact source and observed-output prefix at the next real write instruction. -/
structure FlushLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+43
  frame : WordFrame caller state.cpu.data
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2121920).toBitVec+BitVec.ofNat 64 done)
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- The loop's complete RAM frame retains the original current code bytes. -/
theorem FlushLoop.code (owned : BitVec 64 → Prop) (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base stop : Int64) (done remaining : Nat) (state : WorldState ProcessWorld)
    (resources : FlushResources owned caller base stop payload)
    (loop : FlushLoop caller initial payload base done remaining state) :
    BytesAt state.cpu.data.dmem base.toBitVec flushBytes := by
  rw [loop.frame.memory]
  exact resources.code

/-- A rejected write result terminates with the exact already-observed output prefix. -/
theorem FlushResources.failure (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (fits : sent ≤ payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (FlushResult owned caller base stop initial payload)
      ⟨⟨data,base+45⟩,⟨output,none⟩⟩ := by
  have rejected := flush_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 65 (by decide))
  apply eventually_weaken outputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  apply Or.inr
  refine ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

/-- A final positive write runs every remaining instruction and establishes the caller/output result. -/
theorem FlushResources.finish (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (FlushResult owned caller base stop initial payload)
      ⟨⟨data,base+45⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec flushBytes := by simpa only [frame.memory] using resources.code
  have stack : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [frame.stack] using resources.stackOwned
  have count : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some (payload.size : Int) := by
    simpa only [frame.memory] using resources.countWord
  have returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [frame.memory,frame.stack] using resources.returnWord
  have completed := flush_final_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned
    data base stop (payload.size : Int) code resources.codeOwned stack resources.disjoint (by
      intro offset member
      apply resources.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) positive signed allWritten count returnWord
  have reached := runsWith_output_world stop _ 7 ⟨data,base+45⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken outputMachine _ _ _ ?_ reached
  rintro final ⟨position,returned,sameWorld⟩
  have result := flush_return_frame owned caller data base data.regs.rax final.cpu frame returned resources.disjoint
  apply Or.inl
  refine ⟨position,?_,?_,?_,⟨data.regs.rax.toUInt8,result.1⟩,result.2.1,result.2.2⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stdout
  · rw [sameWorld]
    exact stderr

end Mochi.Machine.Mread.Syscall
