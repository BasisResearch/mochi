import MochiMread.SyscallArchitecture

namespace Mochi.Machine.Mread.Syscall
inductive Return where
  | success (count : Nat)
  | error (errno : Nat)

def Return.Valid : Return → Prop
  | .success n => n < 2^63
  | .error e => 0 < e ∧ e ≤ 4095

def Return.unsigned : Return → Nat
  | .success n => n
  | .error e => 2^64-e

def Return.signed : Return → Int
  | .success n => (n : Int)
  | .error e => -(e : Int)

def Return.word (r : Return) : UInt64 := UInt64.ofNat r.unsigned

theorem return_range (r : Return) (h : r.Valid) :
    r.unsigned < 2^64 ∧ r.word.toNat = r.unsigned ∧
    (r.unsigned ≥ 2^64-4095 ↔ r.signed < 0) ∧
    (r.unsigned ≥ 2^63 ↔ r.signed < 0) := by
  have bound : r.unsigned < 2^64 := by cases r <;> simp_all [Return.Valid, Return.unsigned] <;> omega
  refine ⟨bound, UInt64.toNat_ofNat_of_lt' bound, ?_, ?_⟩
  all_goals cases r <;> simp_all [Return.Valid, Return.unsigned, Return.signed] <;> omega

/-- Userspace return convention on the completed operation snapshot.
RCX, R11 and the six arithmetic flags may independently take arbitrary values. -/
def finish (post : MachineData) (r : Return) (rcx r11 : UInt64) (flags : StatusFlags) : MachineData :=
  {post with regs := {post.regs with rax := r.word, rcx := rcx, r11 := r11}, status := flags}

def ReturnFrame (post : MachineData) (r : Return) (out : MachineData) : Prop :=
  ∃ rcx r11 flags, out = finish post r rcx r11 flags

theorem finish_values (s : MachineData) (r : Return) (c j : UInt64) (f : StatusFlags) :
    (finish s r c j f).regs.rax = r.word ∧ (finish s r c j f).regs.rcx = c ∧
    (finish s r c j f).regs.r11 = j ∧ (finish s r c j f).status = f ∧
    (finish s r c j f).zmms = s.zmms ∧ (finish s r c j f).dmem = s.dmem :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem finish_register_frame (s : MachineData) (r : Return) (c j : UInt64)
    (f : StatusFlags) (reg : Reg64) (ha : reg ≠ .rax) (hc : reg ≠ .rcx) (hj : reg ≠ .r11) :
    (finish s r c j f).regs.get64 reg = s.regs.get64 reg := by
  cases reg <;> simp_all [finish, Reg64s.get64]

theorem return_frame (s : MachineData) (r : Return) (out : MachineData)
    (h : ReturnFrame s r out) :
    out.regs.rax = r.word ∧ out.zmms = s.zmms ∧ out.dmem = s.dmem ∧
    ∀ reg, reg ≠ .rax → reg ≠ .rcx → reg ≠ .r11 → out.regs.get64 reg = s.regs.get64 reg := by
  obtain ⟨c,j,f,rfl⟩ := h
  exact ⟨rfl,rfl,rfl,finish_register_frame s r c j f⟩

/-- Signed two's-complement interpretation, factored before return cases. -/
def signed64 (n : Nat) : Int :=
  if 2*n < 2^64 then (n : Int) else (n : Int)-2^64

/-- The signed interpretation of the returned 64-bit word. -/
theorem return_signed (r : Return) (h : r.Valid) : r.word.toBitVec.toInt = r.signed := by
  have interpret (x : UInt64) : x.toBitVec.toInt = signed64 x.toNat := rfl
  rw [interpret, (return_range r h).2.1]
  cases r with
  | success n =>
    have hn : n < 2^63 := h
    change signed64 n = (n : Int)
    unfold signed64
    rw [ite_eq_left (show 2*n < 2^64 by omega)]
  | error e =>
    have he : 0 < e ∧ e ≤ 4095 := h
    change signed64 (2^64-e) = -(e : Int)
    unfold signed64
    rw [ite_eq_right (show ¬ 2*(2^64-e) < 2^64 by omega)]
    omega

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Bytes observed from the two command output descriptors. -/
structure OutputWorld where
  stdout : ByteArray
  stderr : ByteArray

/-- One completed output write appends its exact copied bytes. -/
def emit (fd : Nat) (world : OutputWorld) (chunk : ByteArray) : OutputWorld :=
  if fd=1 then {world with stdout := world.stdout ++ chunk}
  else {world with stderr := world.stderr ++ chunk}

/-- A syscall can resume the CPU or terminate the process with an exit status. -/
inductive LinuxOutcome where
  | returned (state : MachineState) (world : OutputWorld)
  | exited (status : Nat) (world : OutputWorld)

/-- The Linux output domain used by the 64-KiB reader buffer. Syscalls complete
atomically in this model. Its external assumptions include ordinary stable user
memory, exclusive captured streams, no fatal signal delivery, a faithful Linux
ABI and finite kernel completion. Errors are conservative
valid errno returns. Every successful partial write copies its stated bytes. -/
inductive LinuxOutput (input : Input OutputWorld) : LinuxOutcome → Prop where
  | writeSuccess (fd : Nat) (chunk : ByteArray) (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=1)
      (descriptor : input.state.data.regs.rdi.toNat % 2^32=fd)
      (output : fd=1 ∨ fd=2)
      (count : chunk.size ≤ input.state.data.regs.rdx.toNat)
      (bound : input.state.data.regs.rdx.toNat ≤ 65536)
      (user : input.state.data.regs.rsi.toNat+chunk.size ≤ 2^47)
      (bytes : BytesAt input.state.data.dmem input.state.data.regs.rsi.toBitVec chunk.toList) :
      LinuxOutput input (.returned
        ⟨finish input.state.data (.success chunk.size) rcx r11 flags,(enter input).next⟩
        (emit fd input.pending chunk))
  | writeError (errno : Nat) (rcx r11 : UInt64) (flags : StatusFlags)
      (number : input.state.data.regs.rax=1)
      (valid : 0 < errno ∧ errno ≤ 4095) :
      LinuxOutput input (.returned
        ⟨finish input.state.data (.error errno) rcx r11 flags,(enter input).next⟩ input.pending)
  | exitGroup (number : input.state.data.regs.rax=231) :
      LinuxOutput input (.exited (input.state.data.regs.rdi.toNat % 256) input.pending)

/-- Successful stdout writes use the unchanged Lean reader output action. -/
theorem emit_stdout_spec (world : OutputWorld) (chunk : ByteArray) :
    (Mochi.Disk.R2.Read.put chunk).run world.stdout=
      (Except.ok (), (emit 1 world chunk).stdout) := by rfl

/-- A stderr write retains the stdout stream. -/
theorem emit_stderr_frame (world : OutputWorld) (chunk : ByteArray) :
    (emit 2 world chunk).stdout=world.stdout := by rfl

/-- Every returning Linux output transition has the native result and register frame. -/
theorem linux_output_return_frame (input : Input OutputWorld)
    (state : MachineState) (world : OutputWorld)
    (transition : LinuxOutput input (.returned state world)) :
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
theorem linux_output_exit (input : Input OutputWorld) (status : Nat) (world : OutputWorld)
    (transition : LinuxOutput input (.exited status world)) :
    input.state.data.regs.rax=231 ∧ status=input.state.data.regs.rdi.toNat%256 ∧
      status < 256 ∧ world=input.pending := by
  cases transition with
  | exitGroup number => exact ⟨number,rfl,Nat.mod_lt _ (by decide),rfl⟩

/-- The admitted output interface uses exactly the two syscall numbers. -/
theorem linux_output_number (input : Input OutputWorld) (outcome : LinuxOutcome)
    (transition : LinuxOutput input outcome) :
    input.state.data.regs.rax=1 ∨ input.state.data.regs.rax=231 := by
  cases transition with
  | writeSuccess fd chunk rcx r11 flags number => exact Or.inl number
  | writeError errno rcx r11 flags number => exact Or.inl number
  | exitGroup number => exact Or.inr number

/-- A write has an inhabited modeled reply even when its source range is inaccessible. -/
theorem linux_output_write_available (input : Input OutputWorld)
    (number : input.state.data.regs.rax=1) :
    ∃ outcome, LinuxOutput input outcome := by
  exact ⟨_,.writeError 14 input.state.data.regs.rcx input.state.data.regs.r11 input.state.data.status
    number (by decide)⟩

/-- The emitted exit_group instruction has an inhabited modeled terminal result. -/
theorem linux_output_exit_available (input : Input OutputWorld)
    (number : input.state.data.regs.rax=231) :
    ∃ outcome, LinuxOutput input outcome :=
  ⟨_,.exitGroup number⟩

end Mochi.Machine.Mread.Syscall
