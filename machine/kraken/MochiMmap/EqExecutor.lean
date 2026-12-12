module

public import MochiMmap.Executor
public import MochiMmap.DecodeD
public import MochiMmap.U64Loop

@[expose] public section
namespace Mochi.Machine.Mmap

structure EqExecutor (execute : MachineState → Effects) (base : Int64) : Prop where
  code : ∀ d : MachineData, ∀ pc : Nat, pc < 226 →
    execute ⟨d,base+.ofNat pc⟩ = stepWith fetchD ⟨d,base+.ofNat pc⟩
  mismatch : ∀ d : MachineData, ∀ pc : Nat, 376 ≤ pc → pc < 383 →
    execute ⟨d,base+.ofNat pc⟩ = stepWith fetchD ⟨d,base+.ofNat pc⟩

theorem EqExecutor.base (base : Int64) : EqExecutor (stepWith fetchD) base :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem EqExecutor.runtime (base entry : Int64) (runtime : MachineState → Effects)
    (hs : ∀ pc : Nat, pc < 226 → base+.ofNat pc ≠ entry)
    (hm : ∀ pc : Nat, 376 ≤ pc → pc < 383 → base+.ofNat pc ≠ entry) :
    EqExecutor (withRuntimeUsing fetchD entry runtime) base :=
  ⟨fun d pc hp => withRuntimeUsing_code fetchD entry runtime ⟨d,base+.ofNat pc⟩ (hs pc hp),
   fun d pc hlo hhi => withRuntimeUsing_code fetchD entry runtime ⟨d,base+.ofNat pc⟩ (hm pc hlo hhi)⟩

structure EqLoopFrame (d e : MachineData) : Prop where
  frame : WordFrame d e
  length : e.regs.rcx = d.regs.rcx
  header : e.regs.rdx = d.regs.rdx
  start : e.regs.r8 = d.regs.r8
  array : e.regs.r9 = d.regs.r9
  mapPointer : e.regs.r10 = d.regs.r10

theorem EqLoopFrame.trans {d e f : MachineData} (h : EqLoopFrame d e) (k : EqLoopFrame e f) :
    EqLoopFrame d f :=
  ⟨h.frame.trans k.frame, k.length.trans h.length, k.header.trans h.header,
    k.start.trans h.start, k.array.trans h.array, k.mapPointer.trans h.mapPointer⟩

end Mochi.Machine.Mmap
