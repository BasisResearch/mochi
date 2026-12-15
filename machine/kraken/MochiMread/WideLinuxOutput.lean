import MochiMread.PutSliceLargeSpec

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Linux output for every request through the reader's largest262144-byte chunk.
The RAM, stream, error and architecture contracts are those of the earlier output model. -/
inductive WideLinuxOutput (input : Input OutputWorld) : LinuxOutcome → Prop where
  | writeSuccess (fd : Nat) (chunk : ByteArray) (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=1)
      (descriptor : input.state.data.regs.rdi.toNat % 2^32=fd)
      (output : fd=1 ∨ fd=2)
      (count : chunk.size ≤ input.state.data.regs.rdx.toNat)
      (bound : input.state.data.regs.rdx.toNat ≤ 262144)
      (user : input.state.data.regs.rsi.toNat+chunk.size ≤ 2^47)
      (bytes : BytesAt input.state.data.dmem input.state.data.regs.rsi.toBitVec chunk.toList) :
      WideLinuxOutput input (.returned
        ⟨finish input.state.data (.success chunk.size) rcx r11 flags,(enter input).next⟩
        (emit fd input.pending chunk))
  | writeError (errno : Nat) (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=1)
      (valid : 0 < errno ∧ errno ≤ 4095) :
      WideLinuxOutput input (.returned
        ⟨finish input.state.data (.error errno) rcx r11 flags,(enter input).next⟩ input.pending)
  | exitGroup (number : input.state.data.regs.rax=231) :
      WideLinuxOutput input (.exited (input.state.data.regs.rdi.toNat % 256) input.pending)


/-- Every returning Linux output transition has the native result and register frame. -/
theorem wide_linux_output_return_frame (input : Input OutputWorld)
    (state : MachineState) (world : OutputWorld)
    (transition : WideLinuxOutput input (.returned state world)) :
    ∃ result : Return, result.Valid ∧ ReturnFrame input.state.data result state.data ∧
      state.pc=input.state.pc+2 := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    refine ⟨.success chunk.size,?_,⟨rcx,r11,flags,rfl⟩,rfl⟩
    change chunk.size < 2^63
    omega
  | writeError errno rcx r11 flags number valid =>
    exact ⟨.error errno,valid,⟨rcx,r11,flags,rfl⟩,rfl⟩

/-- A completed exit_group retains the observed output and returns a byte-sized status. -/
theorem wide_linux_output_exit (input : Input OutputWorld) (status : Nat) (world : OutputWorld)
    (transition : WideLinuxOutput input (.exited status world)) :
    input.state.data.regs.rax=231 ∧ status=input.state.data.regs.rdi.toNat%256 ∧
      status < 256 ∧ world=input.pending := by
  cases transition with
  | exitGroup number => exact ⟨number,rfl,Nat.mod_lt _ (by decide),rfl⟩

/-- The admitted output interface uses exactly the two syscall numbers. -/
theorem wide_linux_output_number (input : Input OutputWorld) (outcome : LinuxOutcome)
    (transition : WideLinuxOutput input outcome) :
    input.state.data.regs.rax=1 ∨ input.state.data.regs.rax=231 := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number => exact Or.inl number
  | writeError errno rcx r11 flags number => exact Or.inl number
  | exitGroup number => exact Or.inr number

/-- A write has an inhabited modeled reply even when its source range is inaccessible. -/
theorem wide_linux_output_write_available (input : Input OutputWorld)
    (number : input.state.data.regs.rax=1) :
    ∃ outcome, WideLinuxOutput input outcome := by
  exact ⟨_,.writeError 14 input.state.data.regs.rcx input.state.data.regs.r11 input.state.data.status
    number (by decide)⟩

/-- The emitted exit_group instruction has an inhabited modeled terminal result. -/
theorem wide_linux_output_exit_available (input : Input OutputWorld)
    (number : input.state.data.regs.rax=231) :
    ∃ outcome, WideLinuxOutput input outcome :=
  ⟨_,.exitGroup number⟩


/-- Every earlier bounded-output transition is included in the larger-request relation. -/
theorem wide_linux_output_of_old (input : Input OutputWorld) (outcome : LinuxOutcome)
    (transition : LinuxOutput input outcome) : WideLinuxOutput input outcome := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    exact .writeSuccess fd chunk rcx r11 flags number descriptor output count (by omega) user bytes
  | writeError errno rcx r11 flags number valid => exact .writeError errno rcx r11 flags number valid
  | exitGroup number => exact .exitGroup number

/-- Within the earlier requested-count bound the output relations agree exactly. -/
theorem wide_linux_output_iff_old (input : Input OutputWorld) (outcome : LinuxOutcome)
    (bounded : input.state.data.regs.rdx.toNat≤65536) :
    WideLinuxOutput input outcome ↔ LinuxOutput input outcome := by
  refine ⟨?_,wide_linux_output_of_old input outcome⟩
  intro transition
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number descriptor output count bound user bytes =>
    exact .writeSuccess fd chunk rcx r11 flags number descriptor output count bounded user bytes
  | writeError errno rcx r11 flags number valid => exact .writeError errno rcx r11 flags number valid
  | exitGroup number => exact .exitGroup number

/-- Every readable full write through262144 bytes is an admitted successful Linux transition. -/
theorem wide_linux_output_full_write (input : Input OutputWorld) (fd : Nat)
    (payload : ByteArray) (rcx r11 : UInt64) (flags : StatusFlags)
    (number : input.state.data.regs.rax=1)
    (descriptor : input.state.data.regs.rdi.toNat%2^32=fd) (output : fd=1 ∨ fd=2)
    (count : payload.size=input.state.data.regs.rdx.toNat)
    (bounded : payload.size≤262144)
    (user : input.state.data.regs.rsi.toNat+payload.size≤2^47)
    (bytes : BytesAt input.state.data.dmem input.state.data.regs.rsi.toBitVec payload.toList) :
    WideLinuxOutput input (.returned
      ⟨finish input.state.data (.success payload.size) rcx r11 flags,(enter input).next⟩
      (emit fd input.pending payload)) :=
  .writeSuccess fd payload rcx r11 flags number descriptor output (by omega) (by omega) user bytes

end Mochi.Machine.Mread.Syscall
