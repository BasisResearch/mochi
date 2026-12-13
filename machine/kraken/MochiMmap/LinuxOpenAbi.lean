import MochiMmap.LinuxOpen
import MochiMmap.ByteReturn

namespace Mochi.Machine.Mmap

/-- The standard libc boundary specifies the low int return bits and errno on
failure, preserving the caller-selected resources and System V saved frame. -/
structure LibcOpenReturn (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (d : MachineData) (reply : LinuxOpenReply) (t : MachineState) : Prop where
  frame : ByteReturn owned d t.data.regs.rax.toUInt8 t
  value : t.data.regs.rax.toBitVec.take 32 = reply.result.toBitVec
  errno : match reply.errorNumber with
    | none => True
    | some number => Mem.loadInt t.data.dmem errnoAddress.toBitVec 4 = some number.toNat

/-- Finite libc execution is supplied for valid NUL-terminated path memory,
ordinary available errno/stack RAM and the selected OS response. The exact
read-only/CLOEXEC flags and variadic vector count are the actual call inputs. -/
def LibcOpenContract (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (available : MachineData → LinuxOpenReply → Prop) (entry : Int64)
    (runtime : LinuxOpenReply → MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (reply : LinuxOpenReply) (ret : Int64) (word : Int),
    available d reply → d.regs.rsp.toNat % 16 = 8 →
    d.regs.rsi.toUInt32 = 0x80000 → d.regs.rax.toUInt8 = 0 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime reply ⟨d,entry⟩).All
      (fun t => t.pc = ret ∧ LibcOpenReturn owned errnoAddress d reply t)

/-- A completed libc call consumes exactly one response, including EINTR. -/
def libcOpenExternal (runtime : LinuxOpenReply → MachineState → Effects)
    (s : WorldState LinuxOpenStream) (post : WorldState LinuxOpenStream → Prop) : Prop :=
  (runtime s.world.current s.cpu).All (fun cpu => post ⟨cpu,s.world.advance⟩)

/-- The world summary follows directly from the explicit standard libc contract. -/
theorem libc_open_external_return (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (available : MachineData → LinuxOpenReply → Prop) (entry : Int64)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (ret : Int64) (word : Int)
    (hcontract : LibcOpenContract owned errnoAddress available entry runtime)
    (havailable : available d stream.current) (halign : d.regs.rsp.toNat % 16 = 8)
    (hflags : d.regs.rsi.toUInt32 = 0x80000) (hvectors : d.regs.rax.toUInt8 = 0)
    (hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word)
    (hret : BitVec.ofInt 64 word = ret.toBitVec) :
    libcOpenExternal runtime ⟨⟨d,entry⟩,stream⟩
      (fun t => t.cpu.pc = ret ∧
        LibcOpenReturn owned errnoAddress d stream.current t.cpu ∧ t.world = stream.advance) := by
  apply effects_all_mono _ _ _ ?_ (hcontract d stream.current ret word
    havailable halign hflags hvectors hword hret)
  intro t ht
  exact ⟨ht.1,ht.2,rfl⟩

/-- The runtime result determines the exact TEST/JNS sign despite unconstrained
upper RAX bits. -/
theorem LibcOpenReturn.sign {owned : BitVec 64 → Prop} {errnoAddress : UInt64}
    {d : MachineData} {reply : LinuxOpenReply} {t : MachineState}
    (h : LibcOpenReturn owned errnoAddress d reply t) :
    (t.data.regs.rax.toBitVec.take 32).msb = match reply with
      | .descriptor _ _ => false
      | _ => true := by
  cases reply <;> exact (congrArg BitVec.msb h.value).trans (LinuxOpenReply.result_sign _)

end Mochi.Machine.Mmap
