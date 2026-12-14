import MochiMread.PutCharResponse

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The physical buffer and logical output after one character, including terminal I/O failure. -/
def PutCharResult (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.status=none ∧ final.world.output.stderr=initial.stderr ∧
    (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms ∧
    ∃ pending : ByteArray, pending.size ≤ 65536 ∧
      Mem.loadInt final.cpu.data.dmem (base+2121184).toBitVec 8=some (pending.size : Int) ∧
      BytesAt final.cpu.data.dmem (base+2121216).toBitVec pending.toList ∧
      (Mochi.Disk.R2.Read.put ⟨#[byte]⟩).run (initial.stdout++payload)=
        (Except.ok (),final.world.output.stdout++pending)) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent ≤ payload.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)

/-- Stable resources for the full-buffer write loop and its two actual syscalls. -/
structure PutCharFullResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (payload : ByteArray) (oldByte : Int) : Prop where
  code : BytesAt caller.dmem base.toBitVec putCharBytes
  payloadRead : BytesAt caller.dmem (base+2121216).toBitVec payload.toList
  full : payload.size=65536
  codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec
  countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
    address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index
  byteSlot : Mem.loadInt caller.dmem (base+2121216).toBitVec 1=some oldByte
  countWord : Mem.loadInt caller.dmem (base+2121184).toBitVec 8=some 65536
  returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset < 118 → base+Int64.ofNat offset ≠ stop
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [67,114] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The exact source position, count, character and observed prefix at a current write instruction. -/
structure PutCharWriteLoop (caller : MachineData) (initial : OutputWorld) (payload : ByteArray)
    (byte : UInt8) (base : Int64) (done remaining : Nat) (state : WorldState ProcessWorld) : Prop where
  atCall : state.cpu.pc=base+67
  frame : WordFrame caller state.cpu.data
  number : state.cpu.data.regs.rax=1
  descriptor : state.cpu.data.regs.rdi=1
  count : state.cpu.data.regs.rdx.toNat=remaining
  pointer : state.cpu.data.regs.rsi=UInt64.ofBitVec
    ((base+2121216).toBitVec+BitVec.ofNat 64 done)
  buffer : state.cpu.data.regs.r8=UInt64.ofBitVec (base+2121216).toBitVec
  character : state.cpu.data.regs.r9.toBitVec.take 8=byte.toBitVec
  total : done+remaining=payload.size
  live : state.world.status=none
  stdout : state.world.output.stdout.toList=initial.stdout.toList ++ payload.toList.take done
  stderr : state.world.output.stderr=initial.stderr

/-- A rejected write terminates after exactly the already-emitted prefix. -/
theorem PutCharFullResources.failure (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8) (base stop : Int64) (oldByte : Int)
    (resources : PutCharFullResources owned caller base stop payload oldByte)
    (data : MachineData) (output : OutputWorld) (sent : Nat)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (bad : data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat)
    (fits : sent ≤ payload.size)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList.take sent)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (PutCharResult owned caller base stop initial payload byte)
      ⟨⟨data,base+69⟩,⟨output,none⟩⟩ := by
  have rejected := put_char_bad_response_world data base ⟨output,none⟩ rfl code bad
    (fun current => resources.admission current output 114 (by decide))
  apply eventually_weaken outputMachine _ _ _ ?_ rejected
  rintro final ⟨status,sameOutput⟩
  apply Or.inr
  refine ⟨status,?_,sent,fits,?_⟩
  · rw [sameOutput]
    exact stderr
  · rw [sameOutput]
    exact stdout

/-- A final write inserts the character, returns, and realizes the old Lean output action. -/
theorem PutCharFullResources.finish (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (byte : UInt8) (base stop : Int64) (oldByte : Int)
    (resources : PutCharFullResources owned caller base stop payload oldByte)
    (data : MachineData) (output : OutputWorld)
    (frame : WordFrame caller data)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (buffer : data.regs.r8=UInt64.ofBitVec (base+2121216).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (stdout : output.stdout.toList=initial.stdout.toList ++ payload.toList)
    (stderr : output.stderr=initial.stderr) :
    Eventually outputMachine (PutCharResult owned caller base stop initial payload byte)
      ⟨⟨data,base+69⟩,⟨output,none⟩⟩ := by
  have code : BytesAt data.dmem base.toBitVec putCharBytes := by simpa only [frame.memory] using resources.code
  have stack : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [frame.stack] using resources.stackOwned
  have returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [frame.memory,frame.stack] using resources.returnWord
  have completed := put_char_final_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned data base stop
    byte oldByte 65536 code resources.codeOwned stack resources.byteDisjoint resources.countDisjoint (by
      intro offset member
      apply resources.outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega) positive signed allWritten buffer character
    (by simpa only [frame.memory] using resources.byteSlot)
    (by simpa only [frame.memory] using resources.countWord) returnWord
  have reached := runsWith_output_world stop _ 9 ⟨data,base+69⟩ ⟨output,none⟩ rfl completed
  apply eventually_weaken outputMachine _ _ _ ?_ reached
  rintro final ⟨position,returned,sameWorld⟩
  have result := put_char_return_frame owned caller data base 0 byte final.cpu frame returned
    (by simpa only [show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.add_zero] using resources.byteDisjoint)
    resources.countDisjoint
  have outputEq : initial.stdout++payload=output.stdout := by
    have pair := flush_put_spec initial.stdout payload output.stdout stdout
    have second := congrArg Prod.snd pair
    exact second
  apply Or.inl
  refine ⟨position,?_,?_,⟨1,result.1⟩,result.2,⟨#[byte]⟩,?_,?_,?_,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact stderr
  · change 1 ≤ 65536
    decide
  · rw [returned.2.1]
    have count := put_char_count_word data.dmem base 0 byte (by decide)
    change Mem.loadInt (putCharMemory data.dmem base 0 byte) (base+2121184).toBitVec 8=some (1 : Int) at count
    exact count
  · rw [returned.2.1]
    have inserted := put_char_append_array data.dmem base 0 ByteArray.empty byte (by decide) rfl (by
      intro index bounded
      simp only [ByteArray.toList_empty,List.length_nil] at bounded
      omega)
    simpa [Mochi.Impl.BA.toList_data,ByteArray.data_push] using inserted
  · rw [sameWorld,←outputEq]
    rfl

end Mochi.Machine.Mread.Syscall
