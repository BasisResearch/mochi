import MochiMmap.LinuxOpenAbi
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- A fetched CALL lifts any proved complete library effects into the external
response model, retaining the full saved return address and exact stream step. -/
theorem libc_open_call_world_with (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (pc entry : Int64)
    (a b c z : UInt8) (oldCall : Int) (result : MachineState → Prop)
    (hcode : optionalCpuEngine cpuStep ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ entry)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hentry : cpuStep ⟨nearCallData d (pc+5),entry⟩ = none)
    (hexternal : ∀ post, external ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post =
      libcOpenExternal runtime ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post)
    (hsummary : (runtime stream.current ⟨nearCallData d (pc+5),entry⟩).All
      (fun t => t.pc = pc+5 ∧ result t)) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc = pc+5 ∧ result t.cpu ∧ t.world = stream.advance)
      ⟨⟨d,pc⟩,stream⟩ := by
  let call := nearCallData d (pc+5)
  have hcall : runsWith (optionalCpuEngine cpuStep) entry
      (fun t => t.data = call) 1 ⟨d,pc⟩ := by
    apply near_call_continue (optionalCpuEngine cpuStep) d pc entry entry a b c z oldCall 0
      (fun t => t.data = call) hcode hc ht hs hslot
    simp only [runsWith,↓reduceIte,call]
  have hbefore := runsWith_optional_world cpuStep external entry
    (fun t => t.data = call) 1 ⟨d,pc⟩ stream hcall
  refine eventually_trans (worldWithCpu cpuStep external) _ _ ⟨⟨d,pc⟩,stream⟩ hbefore ?_
  intro s hs
  have heq : s = ⟨⟨call,entry⟩,stream⟩ := by
    rcases s with ⟨⟨data,codePC⟩,world⟩
    rcases hs with ⟨hpc,hdata,hworld⟩
    dsimp only at hpc hdata hworld
    subst codePC
    subst data
    subst world
    rfl
  subst s
  apply step_cps
  simp only [worldWithCpu,hentry,call] at hexternal ⊢
  rw [hexternal]
  apply effects_all_mono _ _ _ ?_ hsummary
  intro t htResult
  exact Eventually.done _ ⟨htResult.1,htResult.2,rfl⟩

/-- The standard-libc open contract instantiates the fetched CALL rule. -/
theorem libc_open_call_world (cpuStep : MachineState → Option Effects)
    (external : WorldState LinuxOpenStream → (WorldState LinuxOpenStream → Prop) → Prop)
    (owned : BitVec 64 → Prop) (errnoAddress : UInt64)
    (available : MachineData → LinuxOpenReply → Prop)
    (runtime : LinuxOpenReply → MachineState → Effects)
    (d : MachineData) (stream : LinuxOpenStream) (pc entry : Int64)
    (a b c z : UInt8) (oldCall : Int)
    (hcode : optionalCpuEngine cpuStep ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ entry)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hentry : cpuStep ⟨nearCallData d (pc+5),entry⟩ = none)
    (hexternal : ∀ post, external ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post =
      libcOpenExternal runtime ⟨⟨nearCallData d (pc+5),entry⟩,stream⟩ post)
    (hcontract : LibcOpenContract owned errnoAddress available entry runtime)
    (havailable : available (nearCallData d (pc+5)) stream.current)
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hflags : (nearCallData d (pc+5)).regs.rsi.toUInt32 = 0x80000)
    (hvectors : (nearCallData d (pc+5)).regs.rax.toUInt8 = 0) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc = pc+5 ∧
        LibcOpenReturn owned errnoAddress (nearCallData d (pc+5)) stream.current t.cpu ∧
        t.world = stream.advance) ⟨⟨d,pc⟩,stream⟩ := by
  apply libc_open_call_world_with cpuStep external runtime d stream pc entry a b c z oldCall
    (fun t => LibcOpenReturn owned errnoAddress (nearCallData d (pc+5)) stream.current t)
    hcode hc ht hs hslot hentry hexternal
  obtain ⟨word,hword,hret⟩ := nearCallData_returnPC d (pc+5)
  exact hcontract (nearCallData d (pc+5)) stream.current
    (pc+5) word havailable halign hflags hvectors hword hret

end Mochi.Machine.Mmap
